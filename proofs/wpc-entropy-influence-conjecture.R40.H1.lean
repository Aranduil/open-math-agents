-- Credit: @asystemoffields
import OMAReductions.R_wpc_entropy_influence_conjecture_R40
/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R40.H1`
We prove all four Phase-69 breakthroughs bundled in
`OMA.R_wpc_entropy_influence_conjecture_R40.H1` purely with finite sums and elementary
calculus (zero `MeasureTheory`, zero integrals, zero interval arithmetic):
1. **Theorem 1 (`P69-2A`, `P69-2C`, `P69-2D`)**: Universal 2-valued full-circle squaring
   `H_G(u^2) ≤ 4 H_G(u)` on EVERY finite abelian group `G`; 100% purely analytic unsorted; phase-flow `H_G'(1) ≤ 2 H_G(1)` and full-circle squaring `H_G(u^2) ≤ 4 H_G(u)` on EVERY; finite abelian group of order 4 (`ZMod 4` and `Ω_2`); arbitrary-weight convex spectral
   mixture closure `2 H(p̄)(1) - H(p̄)'(1) ≥ 2(1 - e^{-1})(1 - max_U p̄(1, U))` on `Ω_2`;; and universal 2-bit spectral marginals `H(W_{i,j})'(1) ≤ 2 H(W_{i,j})(1)` on ALL `Ω_n`.
2. **Theorem 2 (`OP1-4A`, `OP1-4B`)**: Exact slot-capacity & degree-gap identities
   `M_in = 2I - 2S - u` and `2 D_in = 2I - 2S - D_deg`, universal degree-`≤ d` floor; `D_deg ≥ 2 W_{≤ d}(I - 3d)`, global `ψ`-concavity master bound; `u log 2 + uP ≤ u log 2 + M_in ψ(2√(r̄(1-r̄)))`, exact real-Boolean pointwise
   inner-product law `(♡)` (`∑_{U ∌ j} h_U(z) h_U(z ⊕ e_j) = 1 - 2I_j`,
   `∑_{U ∌ j} h_U(z)^2 = P_j(z)`), and coordinatewise Pivotal-Stability Ceiling
   `B_{out,j} ≤ B_{spade,j} ≤ Φ_out(I_j)`.
3. **Theorem 3 (`P69-A1a`)**: Exact 2-parity merged-influence identity, coset entropy drop
   `H(a) - E_s[H(a_s)] ≤ v(I_fold)`, and sharp `φ_1`-potential contraction; `I_fold ≤ min(I_i, I_j) ≤ Φ_{2P}(a) - E_s[Φ_{2P}(a_s)]`.
4. **Theorem 4 (`P69-A2b`, `P69-1B(2)`)**: 3-line universal degree-entropy lemma
   `H(|W|) ≤ (1 + 2 log 2) I(f)` and exact discrete `ln n` cancellation identity; `8⟨N φ, φ^3⟩ - 6⟨N(φ^2), φ^2⟩ = ∑_i E[(φ(x) - φ(x^{⊕ i}))^4]`.
-/
namespace OMA.FEIR40H1
open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped symmDiff
/-! ### Part 0: Core Discrete Fourier, 1-Bit Concavity, Harper, & Calculus Toolkit -/
private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ := ∏ i ∈ S, sgn (x i)
private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ := avg fun x => g x * chi S x
private noncomputable def entF {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ S : Finset (Fin n), negMulLog (fh g S ^ 2)
private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := update x i !(x i)
private noncomputable def di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ := (g (update x i false) - g (update x i true)) / 2
private noncomputable def dirE {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ i, avg fun x => di g i x ^ 2
private noncomputable def infC {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ := ∑ S with i ∈ S, fh g S ^ 2
private noncomputable def h2 (q : ℝ) : ℝ := negMulLog q + negMulLog (1 - q)
private noncomputable def psi (s : ℝ) : ℝ := -(negMulLog (1 + s) + negMulLog (1 - s)) / 2
private noncomputable def artanh (s : ℝ) : ℝ := (log (1 + s) - log (1 - s)) / 2
private noncomputable def gphi (q : ℝ) : ℝ := psi (2 * √(q - q ^ 2))
private noncomputable def vfn (q : ℝ) : ℝ := h2 q + gphi q
private noncomputable def dPair (x y : ℝ) : ℝ := negMulLog ((x + y) / 2) - (negMulLog x + negMulLog y) / 2
private noncomputable def expI (x : ℝ) : ℂ := (Complex.I * (x : ℂ)).exp
private noncomputable def Dfn (δ : ℝ) : ℝ := 1 - Real.cos δ - (δ / 2) * Real.sin δ
private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by cases a <;> cases b <;> norm_num [sgn]
private lemma fl_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : Fin n → Bool => fl x i) := fun x => by ext j; by_cases hj : j = i <;> simp [fl, hj]
private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x := fl_invol i x
private lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) : avg (fun x => g x + h x) = avg g + avg h := by simp only [avg, Finset.sum_add_distrib, mul_add]
private lemma avg_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) : avg (fun x => g x - h x) = avg g - avg h := by simp only [avg, Finset.sum_sub_distrib, mul_sub]
private lemma avg_neg_fn {n : ℕ} (g : (Fin n → Bool) → ℝ) : avg (fun x => -g x) = -avg g := by unfold avg; rw [Finset.sum_neg_distrib]; ring
private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) : avg (fun x => c * g x) = c * avg g := by simp only [avg, ← Finset.mul_sum]; ring
private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := (by positivity); field_simp
private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)
private lemma avg_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) : avg g ≤ avg h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)
private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) : avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by simp only [avg, Finset.mul_sum]; exact Finset.sum_comm
private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (fl x i)) = avg g := by unfold avg; congr 1; exact Equiv.sum_comp (fl_invol i).toPerm g
private lemma avg_symmDiff {n : ℕ} (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (x ∆ z)) = avg g := by have hinv : Function.Involutive (fun x : Fin n → Bool => x ∆ z) := fun x => (by ext i; simp [Pi.symmDiff_apply]); unfold avg; congr 1; exact Equiv.sum_comp hinv.toPerm g
private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) : avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) + avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg; rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]; simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring
private lemma sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (A : Finset ι) (a b : ι → ℝ) : ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) = b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_; rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
      have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) = a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_; rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]; congr 1; exact Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq; have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h); have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h); simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun T => T.erase j) heq
    · rw [Finset.disjoint_left]; intro S hS him; rcases Finset.mem_image.mp him with ⟨T, _, rfl⟩; exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
private lemma chi_flip {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) : chi S (fl x i) = if i ∈ S then -chi S x else chi S x := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]; unfold chi fl; rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]; have hrest : ∏ j ∈ S.erase i, sgn (update x i (!(x i)) j) = ∏ j ∈ S.erase i, sgn (x j) := Finset.prod_congr rfl fun j hj => (by simp [Finset.ne_of_mem_erase hj]); rw [hrest]; cases x i <;> simp [sgn]
  · rw [if_neg hi]; unfold chi fl; exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
private lemma chi_symmDiff {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) : chi S (x ∆ y) = chi S x * chi S y := by unfold chi; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by simp [sgn_xor]
private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) : chi S x * chi T x = chi (S ∆ T) x := by
  have h : ∀ A : Finset (Fin n), chi A x = ∏ i : Fin n, if i ∈ A then sgn (x i) else 1 := fun A => (by unfold chi; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl); rw [h S, h T, h (S ∆ T), ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_; by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]; cases x i <;> norm_num [sgn]
private lemma sum_fset_chi {n : ℕ} (x y : Fin n → Bool) : ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := fun S => (by unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]; exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl); simp_rw [h]; rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by ext S; simp, sum_powerset_prod_ite]; by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]; simp [show ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 from fun i => by
  cases x i <;> norm_num [sgn]]
  · rw [if_neg hxy]; have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_; cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]
private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) : avg (fun x => chi S x) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [chi, avg_const]
  · rw [if_neg hS]; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS; have h1 := avg_flip i (fun x => chi S x); have h2 : avg (fun x => chi S (fl x i)) = -avg (fun x => chi S x) := (by rw [show (fun x => chi S (fl x i)) = fun x => -chi S x from funext fun x => by rw [chi_flip, if_pos hi], avg_neg_fn]); linarith
private lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) : avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by simp_rw [chi_mul_chi, avg_chi]; by_cases h : S = T <;> simp [h]
private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := (by positivity); have h1 : ∑ S : Finset (Fin n), fh g S * chi S x = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    simp only [fh, avg, mul_assoc]; rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1]; simp_rw [sum_fset_chi]; have hdiag : ∑ y : Fin n → Bool, g y * (if y = x then (2 : ℝ) ^ n else 0) = g x * (2 : ℝ) ^ n := by
    have : ∀ y : Fin n → Bool, g y * (if y = x then (2 : ℝ) ^ n else 0) = if y = x then g x * (2 : ℝ) ^ n else 0 := fun y => by by_cases hy : y = x <;> simp [hy]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hdiag, inv_pow]; field_simp
private lemma parseval_inner {n : ℕ} (g h : (Fin n → Bool) → ℝ) : ∑ S : Finset (Fin n), fh g S * fh h S = avg (fun x => g x * h x) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh g S * fh h S
      = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ S : Finset (Fin n), ∑ x, ∑ y, g x * h y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_; rw [sq, mul_mul_mul_comm]; congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, ∑ y, g x * h y * ∑ S : Finset (Fin n), chi S x * chi S y := by congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, g x * h x * (2 : ℝ) ^ n := by congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x * h x) := by
        unfold avg; have h1 : ∑ x : Fin n → Bool, g x * h x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x * h x := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h1, inv_pow]; field_simp
private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) : ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by simpa [sq] using parseval_inner g g
private lemma di_update_self {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) (b : Bool) : di g i (update x i b) = di g i x := by simp [di]
private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ) (hv : ∀ x b, v (update x i b) = v x) : avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool, h x * (sgn (x i) * v x) + h (fl x i) * (sgn (fl x i i) * v (fl x i)) = 2 * (di h i x * v x) := fun x => by
    unfold fl di; rw [Function.update_self, hv x !(x i)]; cases hxi : x i
    · have hf : update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hf]; ring
    · have ht : update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, ht]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x)); have h2 : avg (fun x => h x * (sgn (x i) * v x)) + avg (fun x => h (fl x i) * (sgn (fl x i i) * v (fl x i))) = avg (fun x => 2 * (di h i x * v x)) := (by rw [← avg_add]; exact congrArg avg (funext hpair)); rw [h1, avg_const_mul] at h2; linarith
private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) : fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]; have hneg : ∀ x, di g i (fl x i) * chi S (fl x i) = -(di g i x * chi S x) := fun x => by rw [chi_flip, if_pos hi]; unfold fl; rw [di_update_self]; ring
    have h1 : fh (di g i) S = -fh (di g i) S := by calc fh (di g i) S = avg (fun x => di g i (fl x i) * chi S (fl x i)) := (avg_flip i _).symm
      _ = avg (fun x => -(di g i x * chi S x)) := congrArg avg (funext hneg)
      _ = -fh (di g i) S := avg_neg_fn _
    linarith
  · rw [if_neg hi]; unfold fh; rw [avg_di_mul_indep i g (chi S) fun x b => Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]]; refine congrArg avg (funext fun x => ?_); unfold chi; rw [Finset.prod_insert hi]
private lemma sum_filter_insert {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) : ∑ S : Finset (Fin n) with i ∈ S, F S = ∑ T : Finset (Fin n) with i ∉ T, F (insert i T) := by
  refine Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by
  simp) ?_ ?_ ?_
  · intro S₁ h1 S₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; simpa [Finset.insert_erase h1, Finset.insert_erase h2] using congrArg (insert i) heq
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT; exact ⟨insert i T, by
  simp, Finset.erase_insert hT⟩
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; rw [Finset.insert_erase hS]
private lemma avg_di_sq_eq_infC {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : avg (fun x => di g i x ^ 2) = infC g i := by
  rw [← parseval]; simp_rw [fh_di]; have hsq : ∀ T : Finset (Fin n), (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 = if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hsq, ← Finset.sum_filter]; exact (sum_filter_insert i (fun S => fh g S ^ 2)).symm
private lemma dirE_eq_sum_infC {n : ℕ} (g : (Fin n → Bool) → ℝ) : dirE g = ∑ i : Fin n, infC g i := Finset.sum_congr rfl fun i _ => avg_di_sq_eq_infC g i
private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) : let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y); dirE g = (dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
  intro g0 g1; unfold dirE; rw [Fin.sum_univ_succ]; have h0 : avg (fun x => di g 0 x ^ 2) = avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
    rw [avg_cons]; have hl : ∀ y, di g 0 (Fin.cons false y) ^ 2 = ((g0 y - g1 y) / 2) ^ 2 := fun y => by unfold di; simp [g0, g1]
    have hr : ∀ y, di g 0 (Fin.cons true y) ^ 2 = ((g0 y - g1 y) / 2) ^ 2 := fun y => (by unfold di; simp [g0, g1]); simp_rw [hl, hr]; ring
  have htail : ∀ i : Fin m, avg (fun x => di g i.succ x ^ 2) = (avg (fun y => di g0 i y ^ 2) + avg (fun y => di g1 i y ^ 2)) / 2 := fun i => by
    rw [avg_cons]; have hl : ∀ y, di g i.succ (Fin.cons false y) = di g0 i y := fun y => by unfold di; simp [g0, Fin.cons_update]
    have hr : ∀ y, di g i.succ (Fin.cons true y) = di g1 i y := fun y => (by unfold di; simp [g1, Fin.cons_update]); simp_rw [hl, hr]
  simp_rw [htail]; rw [← Finset.sum_div, Finset.sum_add_distrib, h0]; ring
private lemma fh_fl {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) : fh (fun x => g (fl x i)) S = if i ∈ S then -fh g S else fh g S := by
  unfold fh; rw [← avg_flip i]; have hpt : ∀ x, g (fl (fl x i) i) * chi S (fl x i) = if i ∈ S then -(g x * chi S x) else g x * chi S x := fun x => by rw [fl_fl, chi_flip]; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hpt]; by_cases hi : i ∈ S
  · simp only [hi, ite_true]; exact avg_neg_fn _
  · simp [hi]
private lemma sum_infC_eq_card {n : ℕ} (g : (Fin n → Bool) → ℝ) : ∑ i : Fin n, infC g i = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by unfold infC; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
private lemma fh_shift_expand {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) (z : Fin n → Bool) : fh (fun x => a x * a (x ∆ z)) U = ∑ R : Finset (Fin n), fh a (R ∆ U) * fh a R * chi R z := by
  have hexp : ∀ x, a x * a (x ∆ z) * chi U x = ∑ T : Finset (Fin n), ∑ R : Finset (Fin n), fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x) := fun x => by
    conv_lhs => rw [fourier_inversion a x, fourier_inversion a (x ∆ z)]
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun R _ => ?_; rw [chi_symmDiff R x z, ← chi_mul_chi T U x]; ring
  change avg (fun x => a x * a (x ∆ z) * chi U x) = _; simp_rw [hexp, avg_sum]; have hinner : ∀ T : Finset (Fin n), ∑ R : Finset (Fin n), avg (fun x => fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x)) = fh a T * fh a (T ∆ U) * chi (T ∆ U) z := fun T => by
    have hR : ∀ R : Finset (Fin n), avg (fun x => fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x)) = if R = T ∆ U then fh a T * fh a (T ∆ U) * chi (T ∆ U) z else 0 := fun R => by
      rw [avg_const_mul, avg_chi_mul_chi]; by_cases h : R = T ∆ U
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]; ring
    simp_rw [hR, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]; exact Finset.sum_bij (fun T _ => T ∆ U) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => by have := congrArg (· ∆ U) h; simpa using this)
    (fun R _ => ⟨R ∆ U, Finset.mem_univ _, by simp⟩) (fun _ _ => by rw [symmDiff_symmDiff_cancel_right])
private lemma fh_hU_coeff {n : ℕ} (a : (Fin n → Bool) → ℝ) (U R : Finset (Fin n)) : fh (fun z => fh (fun x => a x * a (x ∆ z)) U) R = fh a (R ∆ U) * fh a R := by
  change avg (fun z => fh (fun x => a x * a (x ∆ z)) U * chi R z) = _; simp_rw [fh_shift_expand, Finset.sum_mul]; rw [avg_sum]; have hQ : ∀ Q : Finset (Fin n), avg (fun z => fh a (Q ∆ U) * fh a Q * chi Q z * chi R z) = if Q = R then fh a (R ∆ U) * fh a R else 0 := fun Q => by
    have hmul : (fun z => fh a (Q ∆ U) * fh a Q * chi Q z * chi R z) = fun z => (fh a (Q ∆ U) * fh a Q) * (chi Q z * chi R z) := funext fun z => (by ring); rw [hmul, avg_const_mul, avg_chi_mul_chi]; split_ifs with h <;> simp [h]
  simp_rw [hQ, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private lemma hU_hyperplane {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) (z : Fin n → Bool) : fh (fun x => a x * a (x ∆ z)) U = chi U z * fh (fun x => a x * a (x ∆ z)) U := by
  unfold fh; conv_lhs => rw [← avg_symmDiff z]
  rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_); have hinv : (x ∆ z) ∆ z = x := by ext i; simp [Pi.symmDiff_apply]
  dsimp only; rw [hinv, chi_symmDiff U x z]; ring
private lemma avg_c_eq_conv {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) : avg (fun z => fh (fun x => a x * a (x ∆ z)) U ^ 2) = ∑ T : Finset (Fin n), fh a T ^ 2 * fh a (T ∆ U) ^ 2 := by
  let hU : (Fin n → Bool) → ℝ := fun z => fh (fun x => a x * a (x ∆ z)) U; change avg (fun z => hU z ^ 2) = _; rw [← parseval hU]; have hR : ∀ R : Finset (Fin n), fh hU R ^ 2 = fh a (R ∆ U) ^ 2 * fh a R ^ 2 := fun R => (by dsimp [hU]; rw [fh_hU_coeff]; ring); simp_rw [hR]; exact Finset.sum_bij (fun R _ => R ∆ U) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => by have := congrArg (· ∆ U) h; simpa using this)
    (fun T _ => ⟨T ∆ U, Finset.mem_univ _, by simp⟩) (fun _ _ => by simp)
private def fsetToBool {n : ℕ} : Finset (Fin n) ≃ (Fin n → Bool) :=
  { toFun := fun Z i => decide (i ∈ Z), invFun := fun z => Finset.univ.filter fun i => z i = true
    left_inv := fun Z => by ext i; simp
    right_inv := fun z => by ext i; cases hzi : z i <;> simp [hzi] }
private lemma chi_fsetToBool_eq {n : ℕ} (U Z : Finset (Fin n)) : chi U (fsetToBool Z) = (-1 : ℝ) ^ (U ∩ Z).card := by
  unfold chi; have h : ∀ i ∈ U, sgn (fsetToBool Z i) = if i ∈ Z then (-1 : ℝ) else 1 := fun i _ => by simp [fsetToBool, sgn]
  rw [Finset.prod_congr rfl h, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; congr 1
private lemma part_bij_U {n : ℕ} (U : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ∑ Z : Finset (Fin n), F Z = ∑ W ∈ Uᶜ.powerset, ∑ T ∈ U.powerset, F (W ∪ T) := by
  rw [← Finset.sum_product']; refine Finset.sum_bij (fun Z _ => (Z \ U, Z ∩ U)) ?_ ?_ ?_ ?_
  · intro Z _; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]; exact ⟨fun i hi => by
  simp [(Finset.mem_sdiff.mp hi).2], Finset.inter_subset_right⟩
  · intro Z1 _ Z2 _ heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2; rw [← Finset.sdiff_union_inter Z1 U, ← Finset.sdiff_union_inter Z2 U, h1, h2]
  · intro p hp; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp; refine ⟨p.1 ∪ p.2, Finset.mem_univ _, ?_⟩
    ext i
    · simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
      · rintro ⟨h1 | h2, hn⟩; exact h1; exact (hn (hp.2 h2)).elim
      · intro h1; exact ⟨Or.inl h1, by
    have := hp.1 h1; simpa using this⟩
    · simp only [Finset.mem_inter, Finset.mem_union]; constructor
      · rintro ⟨h1 | h2, hi⟩; · have := hp.1 h1; simp [hi] at this
        · exact h2
      · intro h2; exact ⟨Or.inr h2, hp.2 h2⟩
  · intro Z _; rw [Finset.sdiff_union_inter]
/-! #### 1-Bit Inequalities, Concavity, Harper, & Calculus Helpers -/
private lemma negMulLog_mul_pos {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) : negMulLog (c * q) = c * negMulLog q - c * q * log c := by
  rcases hq.eq_or_lt with rfl | hqpos
  · simp [negMulLog]
  · unfold negMulLog; rw [log_mul hc.ne' hqpos.ne']; ring
private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · rcases hb.eq_or_lt with rfl | hbpos
    · simp
    · unfold negMulLog; have hla := log_le_log hapos (by linarith : a ≤ a + b); have hlb := log_le_log hbpos (by linarith : b ≤ a + b); nlinarith
private lemma concave_weighted_sum_le {ι : Type*} {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) (t : Finset ι) (w p : ι → ℝ) (hw : ∀ i ∈ t, 0 ≤ w i) (hp : ∀ i ∈ t, p i ∈ s) (hW : 0 < ∑ i ∈ t, w i) : ∑ i ∈ t, w i * f (p i) ≤ (∑ i ∈ t, w i) * f ((∑ i ∈ t, w i * p i) / (∑ i ∈ t, w i)) := by
  set W := ∑ i ∈ t, w i; have hj := hf.le_map_sum (t := t) (w := fun i => w i / W) (p := p) (fun i hi => div_nonneg (hw i hi) hW.le)
    (by rw [← Finset.sum_div]; exact div_self hW.ne') hp
  simp only [smul_eq_mul] at hj; have h1 : ∑ i ∈ t, (w i / W) * f (p i) = (∑ i ∈ t, w i * f (p i)) / W := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ t, (w i / W) * p i = (∑ i ∈ t, w i * p i) / W := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, div_le_iff₀ hW] at hj; linarith
private lemma concaveOn_Icc_of_antitoneOn_deriv {f df : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b) (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (df x) x) (hanti : AntitoneOn df (Set.Ioo a b)) : ConcaveOn ℝ (Set.Icc a b) f := by
  have hlt : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v → ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 → p * f u + q * f v ≤ f (p * u + q * v) := fun u v hu hv huv p q hp hq hpq => by
    set m := p * u + q * v; have hum : u < m := (by have : u = p * u + q * u := (by rw [← add_mul, hpq, one_mul]); dsimp [m]; nlinarith); have hmv : m < v := (by have : v = p * v + q * v := (by rw [← add_mul, hpq, one_mul]); dsimp [m]; nlinarith); obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f df hum (hcont.mono fun t ht => ⟨hu.1.trans ht.1, ht.2.trans (hmv.le.trans hv.2)⟩) fun t ht => hd t ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le (lt_trans ht.2 hmv) hv.2⟩
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f df hmv (hcont.mono fun t ht => ⟨hu.1.trans (hum.le.trans ht.1), ht.2.trans hv.2⟩) fun t ht => hd t ⟨lt_of_le_of_lt (hu.1.trans hum.le) ht.1, lt_of_lt_of_le ht.2 hv.2⟩; have hle := hanti ⟨lt_of_le_of_lt hu.1 hc1.1, lt_of_lt_of_le (lt_trans hc1.2 hmv) hv.2⟩ ⟨lt_of_le_of_lt (hu.1.trans hum.le) hc2.1, lt_of_lt_of_le hc2.2 hv.2⟩ (lt_trans hc1.2 hc2.1).le
    rw [hs1, hs2, div_le_div_iff₀ (sub_pos.mpr hmv) (sub_pos.mpr hum)] at hle; have hmx : m - u = q * (v - u) := (by dsimp [m]; linear_combination u * hpq); have hvm : v - m = p * (v - u) := (by dsimp [m]; linear_combination -v * hpq); rw [hmx, hvm] at hle; have hvu' : 0 < v - u := sub_pos.mpr huv; have hle' : (f v - f m) * q ≤ (f m - f u) * p := le_of_mul_le_mul_right (by linarith) hvu'; have hfm : f m = (p + q) * f m := by rw [hpq, one_mul]
    show p * f u + q * f v ≤ f m; linarith
  refine ⟨convex_Icc a b, fun u hu v hv p q hp hq hpq => ?_⟩; simp only [smul_eq_mul]
  rcases hp.eq_or_lt with rfl | hpp; · simp [show q = 1 by linarith]
  rcases hq.eq_or_lt with rfl | hqp; · simp [show p = 1 by linarith]
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact hlt u v hu hv huv p q hpp hqp hpq
  · rw [← add_mul, ← add_mul, hpq, one_mul, one_mul]
  · rw [add_comm (p * u), add_comm (p * f u)]; exact hlt v u hv hu hvu q p hqp hpp (by linarith)
private lemma hasDerivAt_artanh {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) : HasDerivAt artanh (1 / (1 - s ^ 2)) s := by
  have hd1 : HasDerivAt (fun u => log (1 + u)) (1 / (1 + s)) s := (by have ha : HasDerivAt (fun u => 1 + u) 1 s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)); exact (ha.log h1p.ne').congr_deriv (by ring)); have hd2 : HasDerivAt (fun u => log (1 - u)) (-(1 / (1 - s))) s := by have ha : HasDerivAt (fun u => 1 - u) (-1) s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)); exact (ha.log h1m.ne').congr_deriv (by ring)
  exact ((hd1.fun_sub hd2).div_const 2).congr_deriv (by have h1s : 1 - s ^ 2 ≠ 0 := (by nlinarith); field_simp [h1p.ne', h1m.ne', h1s]; ring)
private lemma hasDerivAt_psi {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) : HasDerivAt psi (artanh s) s := by
  have hd1 : HasDerivAt (fun u => (1 + u) * log (1 + u)) (log (1 + s) + 1) s := by have ha : HasDerivAt (fun u => 1 + u) 1 s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)); exact (ha.fun_mul (ha.log h1p.ne')).congr_deriv (by field_simp [h1p.ne'])
  have hd2 : HasDerivAt (fun u => (1 - u) * log (1 - u)) (-(log (1 - s) + 1)) s := (by have ha : HasDerivAt (fun u => 1 - u) (-1) s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)); exact (ha.fun_mul (ha.log h1m.ne')).congr_deriv (by field_simp [h1m.ne']; ring)); have hfn : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := funext fun u => by unfold psi negMulLog; ring
  rw [hfn]; exact ((hd1.fun_add hd2).div_const 2).congr_deriv (by unfold artanh; ring)
private lemma artanh_gt_self {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : s < artanh s := by
  let g : ℝ → ℝ := fun u => artanh u - u; have hg0 : g 0 = 0 := (by simp [g, artanh]); have hcont : ContinuousOn g (Set.Icc 0 s) := (((continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun u hu => (by linarith [hu.1] : (0 : ℝ) < 1 + u).ne').sub (continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun u hu => (by linarith [hu.2, hs1] : (0 : ℝ) < 1 - u).ne')).div_const 2).sub continuousOn_id
  have hsm : StrictMonoOn g (Set.Icc 0 s) := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont
    (fun u hu => by rw [interior_Icc] at hu; have hd : HasDerivAt g (u ^ 2 / (1 - u ^ 2)) u := ((hasDerivAt_artanh (by linarith [hu.1]) (by linarith [hu.2, hs1])).fun_sub (hasDerivAt_id' u)).congr_deriv (by have : 1 - u ^ 2 ≠ 0 := (by nlinarith [hu.1, hu.2, hs1]); field_simp [this]; ring); rw [hd.deriv]; exact div_pos (sq_pos_of_pos hu.1) (by nlinarith [hu.1, hu.2, hs1]))
  have h := hsm ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0; rw [hg0] at h; dsimp [g] at h; linarith
private lemma pair_ent_eq_gphi (a b : ℝ) : negMulLog (a ^ 2 + b ^ 2) - (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 = (a ^ 2 + b ^ 2) * gphi (b ^ 2 / (a ^ 2 + b ^ 2)) := by
  set r : ℝ := a ^ 2 + b ^ 2; by_cases hr0 : r = 0
  · have ha : a = 0 := (by nlinarith [sq_nonneg a, sq_nonneg b]); have hb : b = 0 := (by nlinarith [sq_nonneg a, sq_nonneg b]); simp [r, ha, hb, negMulLog]
  have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0); set s : ℝ := 2 * |a * b| / r; have hs0 : 0 ≤ s := (by positivity); have hs1 : s ≤ 1 := by
    dsimp [s]; rw [div_le_one hr_pos]; rcases le_or_gt 0 (a * b) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (a - b)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (a + b)]
  have hplus_minus : negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2) = negMulLog (r * (1 + s)) + negMulLog (r * (1 - s)) := by
    have hrs : r * s = 2 * |a * b| := mul_div_cancel₀ _ hr_pos.ne'
    rcases le_or_gt 0 (a * b) with h | h
    · rw [abs_of_nonneg h] at hrs; rw [show (a + b) ^ 2 = r * (1 + s) by dsimp [r] at hrs ⊢; nlinarith, show (a - b) ^ 2 = r * (1 - s) by dsimp [r] at hrs ⊢; nlinarith]
    · rw [abs_of_neg h] at hrs; rw [show (a + b) ^ 2 = r * (1 - s) by dsimp [r] at hrs ⊢; nlinarith, show (a - b) ^ 2 = r * (1 + s) by dsimp [r] at hrs ⊢; nlinarith, add_comm]
  have hlhs : negMulLog r - (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 = r * psi s := (by rw [hplus_minus, negMulLog_mul_pos hr_pos (by linarith), negMulLog_mul_pos hr_pos (by linarith)]; unfold psi negMulLog; ring); have hs_eq : 2 * √(b ^ 2 / r - (b ^ 2 / r) ^ 2) = s := by have h1 : b ^ 2 / r - (b ^ 2 / r) ^ 2 = (|a * b| / r) ^ 2 := (by rw [div_pow, div_pow, sq_abs]; dsimp [r]; field_simp [hr_pos.ne']; ring); rw [h1, sqrt_sq (by positivity)]; dsimp [s]; ring
  rw [hlhs]; unfold gphi; rw [hs_eq]
private lemma dPair_sq_eq_gphi (u v : ℝ) : dPair (u ^ 2) (v ^ 2) = ((u ^ 2 + v ^ 2) / 2) * gphi ((u - v) ^ 2 / (2 * (u ^ 2 + v ^ 2))) := by
  let a := (u + v) / 2; let b := (u - v) / 2; have hu : u = a + b := (by dsimp [a, b]; ring); have hv : v = a - b := (by dsimp [a, b]; ring); have hmid : (u ^ 2 + v ^ 2) / 2 = a ^ 2 + b ^ 2 := (by dsimp [a, b]; ring); unfold dPair; conv_lhs => rw [hmid, hu, hv, pair_ent_eq_gphi]
  rw [← hmid, show b ^ 2 / ((u ^ 2 + v ^ 2) / 2) = (u - v) ^ 2 / (2 * (u ^ 2 + v ^ 2)) by dsimp [b]; rw [div_pow, div_div]; congr 1; ring]
private lemma gphi_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) gphi := by
  let dg : ℝ → ℝ := fun q => ((1 - 2 * q) / √(q - q ^ 2)) * artanh (2 * √(q - q ^ 2)); have hcont : ContinuousOn gphi (Set.Icc 0 1) := by
    have hpsi : Continuous psi := (by have hfn : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := funext fun u => (by unfold psi negMulLog; ring); rw [hfn]; exact ((continuous_mul_log.comp (continuous_const.add continuous_id)).add (continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2); exact (hpsi.comp (continuous_const.mul (continuous_sqrt.comp (continuous_id.sub (continuous_pow 2))))).continuousOn
  have hsymm : ∀ q, gphi (1 - q) = gphi q := fun q => (by unfold gphi; congr 3; ring); have hd : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt gphi (dg q) q := fun q hq => by
    set r : ℝ := √(q - q ^ 2); have hqq : 0 < q - q ^ 2 := (by nlinarith [hq.1, hq.2]); have hr : 0 < r := sqrt_pos.mpr hqq; have hr2 : r ^ 2 = q - q ^ 2 := sq_sqrt hqq.le; have h2r_lt : 2 * r < 1 := (by have : (2 * r) ^ 2 < 1 ^ 2 := (by nlinarith [hq.2]); nlinarith); have hsub : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * q) q := (hasDerivAt_id' q).sub ((hasDerivAt_pow 2 q).congr_deriv (by norm_num))
    have hs_d : HasDerivAt (fun t => 2 * √(t - t ^ 2)) ((1 - 2 * q) / r) q := ((hsub.sqrt hqq.ne').const_mul 2).congr_deriv (by dsimp [r]; field_simp [hr.ne']); exact ((hasDerivAt_psi (by linarith) (by linarith)).comp q hs_d).congr_deriv (by dsimp [dg, r]; ring)
  have hanti : AntitoneOn dg (Set.Ioo 0 (1 / 2)) := by
    have hdg : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt dg ((1 - artanh (2 * √(q - q ^ 2)) / (2 * √(q - q ^ 2))) / (q - q ^ 2)) q := fun q hq => by
      set r : ℝ := √(q - q ^ 2); have hqq : 0 < q - q ^ 2 := (by nlinarith [hq.1, hq.2]); have hr : 0 < r := sqrt_pos.mpr hqq; have hr2 : r ^ 2 = q - q ^ 2 := sq_sqrt hqq.le; have h1m2q : 0 < 1 - 2 * q := (by linarith [hq.2]); have h2r_lt : 2 * r < 1 := (by have : (2 * r) ^ 2 < 1 ^ 2 := (by nlinarith); nlinarith); have hsub : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * q) q := (hasDerivAt_id' q).sub ((hasDerivAt_pow 2 q).congr_deriv (by norm_num))
      have hr_d : HasDerivAt (fun t => √(t - t ^ 2)) ((1 - 2 * q) / (2 * r)) q := (hsub.sqrt hqq.ne').congr_deriv (by dsimp [r]); have hs_d : HasDerivAt (fun t => 2 * √(t - t ^ 2)) ((1 - 2 * q) / r) q := (hr_d.const_mul 2).congr_deriv (by field_simp [hr.ne']); have hA : HasDerivAt (fun t => (1 - 2 * t) / √(t - t ^ 2)) (-(1 / (2 * r ^ 3))) q := by
        have hnum : HasDerivAt (fun t => 1 - 2 * t) (-2) q := (((hasDerivAt_id' q).const_mul 2).const_sub 1).congr_deriv (by norm_num)
        exact (hnum.div hr_d hr.ne').congr_deriv (by
          rw [show (-2 * r - (1 - 2 * q) * ((1 - 2 * q) / (2 * r))) / r ^ 2 = -(4 * r ^ 2 + (1 - 2 * q) ^ 2) / (2 * r ^ 3) by field_simp [hr.ne']; ring, show 4 * r ^ 2 + (1 - 2 * q) ^ 2 = 1 by linarith [hr2]]; ring)
      have hB : HasDerivAt (fun t => artanh (2 * √(t - t ^ 2))) (1 / ((1 - 2 * q) * r)) q := by have hsq : 1 - (2 * r) ^ 2 = (1 - 2 * q) ^ 2 := (by nlinarith [hr2]); exact ((hasDerivAt_artanh (by linarith) (by linarith)).comp q hs_d).congr_deriv (by rw [hsq]; field_simp [h1m2q.ne', hr.ne'])
      exact (hA.mul hB).congr_deriv (by change -(1 / (2 * r ^ 3)) * artanh (2 * r) + (1 - 2 * q) / r * (1 / ((1 - 2 * q) * r)) = (1 - artanh (2 * r) / (2 * r)) / (q - q ^ 2); rw [← hr2]; field_simp [hr.ne', h1m2q.ne']; ring)
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / 2)) (fun q hq => (hdg q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hdg q (interior_subset hq)).differentiableAt.differentiableWithinAt) fun q hq => ?_
    rw [interior_Ioo] at hq; rw [(hdg q hq).deriv]; have hqq : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
    have h2r0 : 0 < 2 * √(q - q ^ 2) := (by positivity); have h2r1 : 2 * √(q - q ^ 2) < 1 := (by have : (2 * √(q - q ^ 2)) ^ 2 < 1 := (by rw [mul_pow, sq_sqrt hqq.le]; nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * q by linarith [hq.2])]); nlinarith); have hgt : 1 < artanh (2 * √(q - q ^ 2)) / (2 * √(q - q ^ 2)) := (one_lt_div h2r0).mpr (artanh_gt_self h2r0 h2r1); exact div_nonpos_of_nonpos_of_nonneg (by linarith) hqq.le
  have hpos : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ dg q := fun q hq => by
    dsimp [dg]; have hqq : 0 < q - q ^ 2 := (by nlinarith [hq.1, hq.2]); have h2r0 : 0 < 2 * √(q - q ^ 2) := by positivity
    have h2r1 : 2 * √(q - q ^ 2) < 1 := (by have : (2 * √(q - q ^ 2)) ^ 2 < 1 := (by rw [mul_pow, sq_sqrt hqq.le]; nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * q by linarith [hq.2])]); nlinarith); exact mul_nonneg (div_nonneg (by linarith [hq.2]) (sqrt_nonneg _)) (le_trans h2r0.le (artanh_gt_self h2r0 h2r1).le)
  have hmono : MonotoneOn gphi (Set.Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (hcont.mono fun _ h => ⟨h.1, by linarith [h.2]⟩)
    (fun q hq => by rw [interior_Icc] at hq; exact (hd q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => by rw [interior_Icc] at hq; rw [(hd q hq).deriv]; exact hpos q hq)
  have hhalf : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) gphi := concaveOn_Icc_of_antitoneOn_deriv (by norm_num) (hcont.mono fun _ h => ⟨h.1, by linarith [h.2]⟩) hd hanti; refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩; simp only [smul_eq_mul]
  have hmain : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v → ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 → p * gphi u + q * gphi v ≤ gphi (p * u + q * v) := fun u v hu hv huv p q hp hq hpq => by
    by_cases hv12 : v ≤ 1 / 2
    · simpa only [smul_eq_mul] using hhalf.2 ⟨hu.1, le_trans huv hv12⟩ ⟨hv.1, hv12⟩ hp hq hpq
    · by_cases hu12 : 1 / 2 ≤ u
      · have h1 := hhalf.2 (x := 1 - v) (y := 1 - u) ⟨by linarith [hv.2], by linarith⟩ ⟨by linarith [hu.2], by linarith⟩ hq hp (by linarith)
        simp only [smul_eq_mul] at h1; rw [hsymm v, hsymm u] at h1; rw [show q * (1 - v) + p * (1 - u) = 1 - (p * u + q * v) by
      nlinarith, hsymm] at h1; linarith
      · push Not at hv12 hu12; set m := p * u + q * v; set m' := p * u + q * (1 - v)
        have hm'_nn : 0 ≤ m' := (by dsimp [m']; nlinarith [hu.1, hv.2]); have hm_mono : gphi m' ≤ gphi m := by
          by_cases hm12 : m ≤ 1 / 2
          · exact hmono ⟨hm'_nn, by
          dsimp [m, m'] at hm12 ⊢; nlinarith⟩ ⟨by dsimp [m]; nlinarith [hu.1, hv.1], hm12⟩ (by dsimp [m, m']; nlinarith)
          · have h1mm : 1 - m ≤ 1 / 2 := (by linarith); have := hmono ⟨hm'_nn, by dsimp [m, m']; nlinarith⟩ ⟨by dsimp [m]; nlinarith [hu.2, hv.2], h1mm⟩ (by dsimp [m, m']; nlinarith); rwa [hsymm] at this
        have h2 := hhalf.2 (x := u) (y := 1 - v) ⟨hu.1, hu12.le⟩ ⟨by linarith [hv.2], by linarith⟩ hp hq hpq; simp only [smul_eq_mul] at h2; rw [hsymm v] at h2; linarith
  rcases le_total x y with hxy | hyx
  · exact hmain x y hx hy hxy a b ha hb hab
  · rw [add_comm (a * x), add_comm (a * gphi x)]; exact hmain y x hy hx hyx b a hb ha (by linarith)
private lemma h2_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) h2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab; have h2' := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (sub_nonneg.mpr hx.2)) (Set.mem_Ici.mpr (sub_nonneg.mpr hy.2)) ha hb hab; have hc : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := (by simp only [smul_eq_mul]; nlinarith); rw [hc] at h2'; unfold h2; simp only [smul_eq_mul] at h1 h2' ⊢; linarith
private lemma vfn_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) vfn := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := h2_concaveOn.2 hx hy ha hb hab; have h2' := gphi_concaveOn.2 hx hy ha hb hab; simp only [smul_eq_mul, vfn] at h1 h2' ⊢; linarith
private lemma jensen_ent_card {α : Type*} (S : Finset α) (p : α → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x) (hV : 0 < ∑ x ∈ S, p x) : 0 < S.card ∧ ∑ x ∈ S, negMulLog (p x) ≤ (∑ x ∈ S, p x) * log (S.card : ℝ) + negMulLog (∑ x ∈ S, p x) := by
  set V := ∑ x ∈ S, p x; have hS_pos_nat : 0 < S.card := (by by_contra h0; push Not at h0; have hem : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0); simp [V, hem] at hV); refine ⟨hS_pos_nat, ?_⟩; have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat; have hpt : ∀ x ∈ S, negMulLog (p x) - p x * log (S.card : ℝ) + p x * log V ≤ V / (S.card : ℝ) - p x := fun x hx => by
    rcases (hp x hx).eq_or_lt with h0 | hpx
    · rw [← h0]; simp only [negMulLog_zero, zero_mul, sub_zero, add_zero]; exact div_nonneg hV.le hS_pos.le
    · have hlog := log_le_sub_one_of_pos (div_pos hV (mul_pos hS_pos hpx)); rw [log_div hV.ne' (mul_pos hS_pos hpx).ne', log_mul hS_pos.ne' hpx.ne'] at hlog; have hm := mul_le_mul_of_nonneg_left hlog hpx.le; have hsimp : p x * (V / ((S.card : ℝ) * p x) - 1) = V / (S.card : ℝ) - p x := (by field_simp [hpx.ne', hS_pos.ne']); unfold negMulLog; linarith
  have hsum := Finset.sum_le_sum hpt; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ V hS_pos.ne', sub_self] at hsum; dsimp [V] at hsum; unfold negMulLog at hsum ⊢; linarith
private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) ≤ log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0; simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0); let h : ℝ → ℝ := fun x => 2 * x * log 2 - (a + x) * log (a + x) + a * log a + x * log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) - log 2 * (a - b) = h b := (by dsimp [h]; have habpos : 0 < a + b := (by linarith); rw [log_div (by norm_num) habpos.ne', one_div, one_div, log_inv, log_inv]; ring); linarith
    have hh0 : h 0 = 0 := (by simp [h]); have hha : h a = 0 := (by dsimp [h]; rw [show a + a = 2 * a by ring, log_mul (by norm_num) hapos.ne']; ring); have hcont : ContinuousOn h (Set.Icc 0 a) := (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).sub (continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _))).add continuousOn_const |>.add continuous_mul_log.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt h (log (4 * x / (a + x))) x := fun x hx => by
      have hxpos : 0 < x := hx.1; have haxpos : 0 < a + x := (by linarith); have hd1 : HasDerivAt (fun t => 2 * t * log 2) (2 * log 2) x := (((hasDerivAt_id' x).const_mul 2).mul_const (log 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t => (a + t) * log (a + t)) (log (a + x) + 1) x := (by have ha_add : HasDerivAt (fun t => a + t) 1 x := ((hasDerivAt_const x a).fun_add (hasDerivAt_id' x)).congr_deriv (by ring); exact (ha_add.fun_mul (ha_add.log haxpos.ne')).congr_deriv (by field_simp [haxpos.ne'])); have hd3 : HasDerivAt (fun t => t * log t) (log x + 1) x := ((hasDerivAt_id' x).fun_mul (hasDerivAt_log hxpos.ne')).congr_deriv (by field_simp [hxpos.ne'])
      exact (((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * log a))).fun_add hd3).congr_deriv (by rw [log_div (by positivity) haxpos.ne', log_mul (by norm_num) hxpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring)
    have hanti : AntitoneOn h (Set.Icc 0 (a / 3)) := antitoneOn_of_deriv_nonpos (convex_Icc 0 (a / 3)) (hcont.mono (Set.Icc_subset_Icc_right (by linarith)))
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt)
      fun x hx => by rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]; exact log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1])) ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.2]))
    have hmono : MonotoneOn h (Set.Icc (a / 3) a) := monotoneOn_of_deriv_nonneg (convex_Icc (a / 3) a) (hcont.mono (Set.Icc_subset_Icc_left (by linarith)))
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt)
      fun x hx => by rw [interior_Icc] at hx; rw [(hderiv x ⟨by linarith [hx.1], hx.2⟩).deriv]; exact log_nonneg ((one_le_div (by linarith [hx.1])).mpr (by linarith [hx.1]))
    rcases le_total b (a / 3) with hle | hge
    · rw [← hh0]; exact hanti ⟨le_rfl, by
    linarith⟩ ⟨hb0, hle⟩ hb0
    · rw [← hha]; exact hmono ⟨hge, hba⟩ ⟨by linarith, le_rfl⟩ hba
private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 2 * negMulLog (avg fun x => if f x then (1 : ℝ) else 0) ≤ log 2 * dirE (fun x => sgn (f x)) := by
  intro n; induction n with
  | zero =>
    intro f; have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]; simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]; cases f Fin.elim0 <;> simp [negMulLog]
  | succ n ih =>
    intro f; let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y); let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y); set p0 := avg fun y => if f0 y then (1 : ℝ) else 0; set p1 := avg fun y => if f1 y then (1 : ℝ) else 0; have hp0_nn : 0 ≤ p0 := avg_nonneg fun y => (by split_ifs <;> norm_num); have hp1_nn : 0 ≤ p1 := avg_nonneg fun y => (by split_ifs <;> norm_num)
    have hp_eq : avg (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avg_cons _; have hdiff_le : |p0 - p1| ≤ avg fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2 := by
      have hsub : p0 - p1 = avg fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0) := (by dsimp [p0, p1]; rw [← avg_sub]); rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity); cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * negMulLog ((p0 + p1) / 2) - (negMulLog p0 + negMulLog p1) ≤ log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, negMulLog x = x * log (1 / x) := fun x => (by unfold negMulLog; rw [one_div, log_inv]; ring); have hhalf : 2 * ((p0 + p1) / 2 * log (1 / ((p0 + p1) / 2))) = (p0 + p1) * log (2 / (p0 + p1)) := by rw [one_div_div]; ring
      rw [hrew, hrew, hrew, hhalf]; rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; rw [hp_eq, dirE_cons (fun x => sgn (f x))]; linarith [mul_le_mul_of_nonneg_left hdiff_le hlog2, ih f0, ih f1]
private lemma h2_var_le_two_log2_inf {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha_bool : ∀ x, a x ^ 2 = 1) : h2 (1 - fh a ∅ ^ 2) ≤ 2 * log 2 * ∑ i : Fin n, infC a i := by
  let f : (Fin n → Bool) → Bool := fun x => decide (a x = -1)
  have haf : a = sgn ∘ f := funext fun x => by rcases sq_eq_one_iff.mp (ha_bool x) with h1 | h1 <;> simp [f, h1, sgn]
  rw [haf]; set s := sgn ∘ f; set V := 1 - fh s ∅ ^ 2; set I := ∑ i : Fin n, infC s i; have hsum_sq : ∑ U : Finset (Fin n), fh s U ^ 2 = 1 := (by rw [parseval]; simp [s, sgn_sq, avg_const]); have hfh_le : |fh s ∅| ≤ 1 := (by have hsq : fh s ∅ ^ 2 ≤ 1 := (by rw [← hsum_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)); exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩); set μ := (1 - |fh s ∅|) / 2; have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ_half : μ ≤ 1 / 2 := (by dsimp [μ]; linarith [abs_nonneg (fh s ∅)]); have hV_eq : V = 4 * μ * (1 - μ) := (by have hab : fh s ∅ ^ 2 = |fh s ∅| ^ 2 := (sq_abs _).symm; dsimp [V, μ] at hab ⊢; nlinarith); have hV0 : 0 ≤ V := (by rw [hV_eq]; nlinarith); have hV1 : V ≤ 1 := (by rw [hV_eq]; nlinarith [sq_nonneg (2 * μ - 1)]); have hharp : 4 * negMulLog μ ≤ 2 * log 2 * I := by
    set q := avg fun x => if f x then (1 : ℝ) else 0; have hfh0 : fh s ∅ = 1 - 2 * q := by
      have h1 : ∀ x : Fin n → Bool, s x * chi ∅ x = 1 - 2 * (if f x then (1 : ℝ) else 0) := fun x => by simp only [s, Function.comp_apply, chi, Finset.prod_empty, mul_one]; cases f x <;> norm_num [sgn]
      unfold fh; simp_rw [h1]; rw [avg_sub, avg_const, avg_const_mul]
    have hmin : μ = min q (1 - q) := by
      dsimp [μ]; rw [hfh0]; rcases le_total q (1 / 2) with hle | hge
      · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
    have hdir : 2 * negMulLog μ ≤ log 2 * I := by
      rw [hmin]; change _ ≤ log 2 * ∑ i : Fin n, infC s i; rw [← dirE_eq_sum_infC]
      rcases le_total q (1 - q) with hle | hge
      · rw [min_eq_left hle]; exact harper_cube n f
      · rw [min_eq_right hge]
        have hnot_q : avg (fun x => if !f x then (1 : ℝ) else 0) = 1 - q := by have : ∀ x, (if !f x then (1 : ℝ) else 0) = 1 - (if f x then (1 : ℝ) else 0) := fun x => (by cases f x <;> norm_num); simp_rw [this]; rw [avg_sub, avg_const]
        have hnot_dirE : dirE (fun x => sgn (!f x)) = dirE s := by unfold dirE; refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => ?_); unfold di; simp only [s, Function.comp_apply]; cases f (update x i false) <;> cases f (update x i true) <;> norm_num [sgn]
        rw [← hnot_q, ← hnot_dirE]; exact harper_cube n (fun x => !f x)
    linarith
  suffices hh2_le_4L : h2 V ≤ 4 * negMulLog μ from hh2_le_4L.trans hharp
  rcases hμ0.eq_or_lt with h0 | hμ_pos
  · have hV0' : V = 0 := (by rw [hV_eq, ← h0]; ring); rw [hV0', ← h0]; simp [h2, negMulLog]
  · by_cases hμ4 : μ ≤ 1 / 4
    · have hV_le : V ≤ 4 * μ := by rw [hV_eq]; nlinarith
      have hnml_1mV : negMulLog (1 - V) ≤ V := by
        rcases (show 0 ≤ 1 - V by
        linarith).eq_or_lt with h1 | h1p
        · rw [← h1, negMulLog_zero]; exact hV0
        · have h := log_le_sub_one_of_pos (one_div_pos.mpr h1p); rw [one_div, log_inv] at h; have hm := mul_le_mul_of_nonneg_left h h1p.le; have hsimp : (1 - V) * ((1 - V)⁻¹ - 1) = V := (by field_simp [h1p.ne']; ring); unfold negMulLog; linarith
      have hmono : MonotoneOn (fun t : ℝ => negMulLog t + t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by have hfn : (fun t : ℝ => negMulLog t + t) = fun t => -(t * log t) + t := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact (continuous_mul_log.neg.add continuous_id).continuousOn)
          (fun t ht => by rw [interior_Icc] at ht; have hfn : (fun u : ℝ => negMulLog u + u) = fun u => -(u * log u) + u := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact ((((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.1.ne')).neg).fun_add (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [interior_Icc] at ht; have hd : HasDerivAt (fun u : ℝ => negMulLog u + u) (-log t) t := (by have hfn : (fun u : ℝ => negMulLog u + u) = fun u => -(u * log u) + u := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact ((((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.1.ne')).neg).fun_add (hasDerivAt_id' t)).congr_deriv (by field_simp [ht.1.ne']; ring)); rw [hd.deriv]; exact neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le))
      have hstep := hmono ⟨hV0, hV1⟩ ⟨by linarith, by linarith⟩ hV_le; have h4μ : negMulLog (4 * μ) + 4 * μ = 4 * negMulLog μ + 4 * μ * (1 - 2 * log 2) := (by unfold negMulLog; rw [log_mul (by norm_num) hμ_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring); have hlog2_gt : (1 : ℝ) < 2 * log 2 := (by linarith [log_two_gt_d9]); unfold h2; linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * μ) (by linarith : 1 - 2 * log 2 ≤ 0)]
    · push Not at hμ4
      have hh2_le_log2 : h2 V ≤ log 2 := by
        have h := jensen_ent_card (Finset.univ : Finset Bool) (fun b => if b then V else 1 - V) (fun b _ => by cases b <;> simp [hV0, sub_nonneg.mpr hV1]) (by simp)
        have hsum_b : ∑ b : Bool, (if b then V else 1 - V) = 1 := (by simp); have hL_b : ∑ b : Bool, negMulLog (if b then V else 1 - V) = h2 V := (by simp [h2]); have hcard2 : ((Finset.univ : Finset Bool).card : ℝ) = 2 := (by norm_num); rw [hsum_b, hL_b, hcard2, negMulLog_one, one_mul, add_zero] at h; exact h.2
      have h4L_ge : log 2 ≤ 4 * negMulLog μ := by
        have hlog_ge : log 2 ≤ -log μ := by have hinv : (2 : ℝ) ≤ μ⁻¹ := (le_inv_comm₀ hμ_pos (by norm_num : (0 : ℝ) < 2)).mp (by linarith); have := log_le_log (by norm_num) hinv; rwa [log_inv] at this
        unfold negMulLog; calc log 2 = 4 * (1 / 4) * log 2 := by ring
          _ ≤ 4 * μ * (-log μ) := mul_le_mul (by linarith) hlog_ge (log_pos one_lt_two).le (by positivity)
          _ = 4 * (-μ * log μ) := by ring
      linarith
private lemma ent_pair_convex {ι : Type*} [Fintype ι] (w a b : ι → ℝ) (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) : dPair (∑ y, w y * a y) (∑ y, w y * b y) ≤ ∑ y, w y * dPair (a y) (b y) := by
  set A := ∑ y, w y * a y; set B := ∑ y, w y * b y; have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y); have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y); have hphi : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → dPair x y = (x + y) / 2 * log 2 + (negMulLog (x + y) - negMulLog x - negMulLog y) / 2 := fun x y hx hy => by
    by_cases hxy : x + y = 0
    · have hx0 : x = 0 := (by linarith); have hy0 : y = 0 := (by linarith); simp [dPair, hx0, hy0, negMulLog]
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy); simp only [dPair, negMulLog]; rw [log_div hxy_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
  suffices hunnorm : negMulLog (A + B) - negMulLog A - negMulLog B ≤ ∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) by
    rw [hphi A B hA_nn hB_nn]; have hrhs : ∑ y, w y * dPair (a y) (b y) = (A + B) / 2 * log 2 + (∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y))) / 2 := by
      have h1' : ∑ y, w y * dPair (a y) (b y) = ∑ y, (w y * ((a y + b y) / 2 * log 2) + w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) / 2) := Finset.sum_congr rfl fun y _ => (by rw [hphi (a y) (b y) (ha y) (hb y)]; ring); rw [h1', Finset.sum_add_distrib, ← Finset.sum_div]; congr 1; dsimp [A, B]; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrhs]; linarith
  by_cases hAB0 : A + B = 0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := (by linarith); rw [hA0, hB0]; simp only [add_zero, negMulLog_zero, sub_self]; have hzero : ∀ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) = 0 := fun y => by
      have h1 : w y * a y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hw z) (ha z)).mp hA0 y (Finset.mem_univ y); have h2 : w y * b y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hw z) (hb z)).mp hB0 y (Finset.mem_univ y)
      rcases mul_eq_zero.mp h1 with hwy | hay
      · rw [hwy, zero_mul]
      · rcases mul_eq_zero.mp h2 with hwy | hby
        · rw [hwy, zero_mul]
        · rw [hay, hby]; simp [negMulLog]
    rw [Finset.sum_eq_zero fun y _ => hzero y]
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB0); have h1 : ∀ (c : ι → ℝ), (∀ y, 0 ≤ c y) → (∀ y, c y ≤ a y + b y) → ∀ y : ι, w y * c y * log ((∑ z, w z * c z) / (A + B)) ≤ w y * c y * log (c y / (a y + b y)) + w y * ((∑ z, w z * c z) / (A + B) * (a y + b y) - c y) := fun c hc hcle y => by
    set C : ℝ := ∑ z, w z * c z; have hC_nn : 0 ≤ C := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hc z); by_cases hwy : w y * c y = 0
    · rw [hwy, zero_mul, zero_mul, zero_add]; rcases mul_eq_zero.mp hwy with hw0 | hc0
      · rw [hw0, zero_mul]
      · rw [hc0, sub_zero]; exact mul_nonneg (hw y) (mul_nonneg (div_nonneg hC_nn hAB_pos.le) (add_nonneg (ha y) (hb y)))
    · have hw_pos : 0 < w y := lt_of_le_of_ne (hw y) fun h => hwy (by rw [← h, zero_mul])
      have hc_pos : 0 < c y := lt_of_le_of_ne (hc y) fun h => hwy (by rw [← h, mul_zero]); have hab_pos : 0 < a y + b y := lt_of_lt_of_le hc_pos (hcle y); have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hw_pos hc_pos) (Finset.single_le_sum (f := fun z => w z * c z) (fun z _ => mul_nonneg (hw z) (hc z)) (Finset.mem_univ y))
      have hlog := log_le_sub_one_of_pos (div_pos (div_pos hC_pos hAB_pos) (div_pos hc_pos hab_pos)); rw [log_div (div_pos hC_pos hAB_pos).ne' (div_pos hc_pos hab_pos).ne'] at hlog; have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hw_pos hc_pos).le; have hsimp : w y * c y * ((C / (A + B)) / (c y / (a y + b y)) - 1) = w y * (C / (A + B) * (a y + b y) - c y) := (by field_simp [hc_pos.ne', hAB_pos.ne', hab_pos.ne']); linarith
  have hsum_a := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 a ha (fun z => by linarith [hb z]) y; have hsum_b := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 b hb (fun z => by linarith [ha z]) y; simp_rw [Finset.sum_add_distrib] at hsum_a hsum_b; have hcancel : (∑ y, w y * (A / (A + B) * (a y + b y) - a y)) + (∑ y, w y * (B / (A + B) * (a y + b y) - b y)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun y _ => ?_; have h1' : A / (A + B) + B / (A + B) = 1 := (by field_simp [hAB_pos.ne']); have h2' : w y * (A / (A + B) * (a y + b y) - a y) + w y * (B / (A + B) * (a y + b y) - b y) = w y * ((A / (A + B) + B / (A + B) - 1) * (a y + b y)) := (by ring); rw [h2', h1']; ring
  have hL_eq : (∑ y, w y * a y * log (A / (A + B))) + (∑ y, w y * b y * log (B / (A + B))) = negMulLog (A + B) - negMulLog A - negMulLog B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; change A * log (A / (A + B)) + B * log (B / (A + B)) = _; simp only [negMulLog]; by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := (by linarith); rw [hA0, zero_add, log_div hB0 hB0]; ring
    · by_cases hB0 : B = 0
      · rw [hB0, add_zero, log_div hA0 hA0]; ring
      · rw [log_div hA0 hAB_pos.ne', log_div hB0 hAB_pos.ne']; ring
  have hR_eq : (∑ y, w y * a y * log (a y / (a y + b y))) + (∑ y, w y * b y * log (b y / (a y + b y))) = ∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_; simp only [negMulLog]; by_cases hab0 : a y + b y = 0
    · have ha0 : a y = 0 := (by linarith [ha y, hb y]); have hb0 : b y = 0 := (by linarith [ha y, hb y]); rw [ha0, hb0]; ring
    · have hab_pos : 0 < a y + b y := lt_of_le_of_ne (add_nonneg (ha y) (hb y)) (Ne.symm hab0); by_cases ha0 : a y = 0
      · by_cases hb0 : b y = 0
        · rw [ha0, hb0]; ring
        · rw [ha0, zero_add, log_div hb0 hb0]; ring
      · by_cases hb0 : b y = 0
        · rw [hb0, add_zero, log_div ha0 ha0]; ring
        · rw [log_div ha0 hab_pos.ne', log_div hb0 hab_pos.ne']; ring
  change (∑ y, w y * a y * log (A / (A + B))) ≤ (∑ x, w x * a x * log (a x / (a x + b x))) + (∑ x, w x * (A / (A + B) * (a x + b x) - a x)) at hsum_a; change (∑ y, w y * b y * log (B / (A + B))) ≤ (∑ x, w x * b x * log (b x / (a x + b x))) + (∑ x, w x * (B / (A + B) * (a x + b x) - b x)) at hsum_b; linarith
private lemma ent_tensorize_powerset {n : ℕ} (A : Finset (Fin n)) : ∀ (F : Finset (Fin n) → ℝ), (∀ T ∈ A.powerset, 0 ≤ F T) → let μ (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G T
    negMulLog (μ F) - μ (fun T => negMulLog (F T)) ≤ ∑ j ∈ A, μ (fun T => dPair (F T) (F (T ∆ {j}))) := by
  induction A using Finset.induction with
  | empty => intro F _ μ; simp [μ]
  | @insert j A hj ih =>
    intro F hF μ; have hdisj : Disjoint A.powerset (A.powerset.image (insert j)) := by rw [Finset.disjoint_left]; intro S hS him; rcases Finset.mem_image.mp him with ⟨T, _, rfl⟩; exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
    have hinj : Set.InjOn (insert j) (A.powerset : Set (Finset (Fin n))) := fun S₁ h1 S₂ h2 heq => by have h1' : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp h1 h); have h2' : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp h2 h); simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using congrArg (fun T => T.erase j) heq
    have hsplit : ∀ G : Finset (Fin n) → ℝ, μ G = (((2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G T) + ((2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G (insert j T))) / 2 := fun G => by dsimp [μ]; rw [Finset.card_insert_of_notMem hj, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, pow_succ]; ring
    let μA (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G T; let F0 : Finset (Fin n) → ℝ := fun T => F T; let F1 : Finset (Fin n) → ℝ := fun T => F (insert j T); have hF0 : ∀ T ∈ A.powerset, 0 ≤ F0 T := fun T hT => hF T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans (Finset.subset_insert j A)))
    have hF1 : ∀ T ∈ A.powerset, 0 ≤ F1 T := fun T hT => hF (insert j T) (Finset.mem_powerset.mpr (Finset.insert_subset_insert j (Finset.mem_powerset.mp hT))); have hpair := ent_pair_convex (ι := {T : Finset (Fin n) // T ∈ A.powerset}) (fun _ => (2 : ℝ)⁻¹ ^ A.card) (fun T => F0 T.1) (fun T => F1 T.1) (fun _ => by positivity) (fun T => hF0 T.1 T.2) (fun T => hF1 T.1 T.2)
    have hsum_sub : ∀ G : Finset (Fin n) → ℝ, (∑ T : {T : Finset (Fin n) // T ∈ A.powerset}, (2 : ℝ)⁻¹ ^ A.card * G T.1) = μA G := fun G => (by rw [← Finset.mul_sum, Finset.sum_coe_sort A.powerset G]); rw [hsum_sub F0, hsum_sub F1, hsum_sub (fun T => dPair (F0 T) (F1 T))] at hpair; have hhead : μ (fun T => dPair (F T) (F (T ∆ {j}))) = μA (fun T => dPair (F0 T) (F1 T)) := by
      rw [hsplit]; have h1 : ∀ T ∈ A.powerset, T ∆ {j} = insert j T := fun T hT => by have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.mp hT h); ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT]
      have h2 : ∀ T ∈ A.powerset, (insert j T) ∆ {j} = T := fun T hT => by have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.mp hT h); ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT]
      have ha : ∑ T ∈ A.powerset, dPair (F T) (F (T ∆ {j})) = ∑ T ∈ A.powerset, dPair (F0 T) (F1 T) := Finset.sum_congr rfl fun T hT => (by rw [h1 T hT]); have hb : ∑ T ∈ A.powerset, dPair (F (insert j T)) (F ((insert j T) ∆ {j})) = ∑ T ∈ A.powerset, dPair (F0 T) (F1 T) := Finset.sum_congr rfl fun T hT => (by rw [h2 T hT]; unfold dPair; dsimp [F0, F1]; rw [add_comm (F (insert j T)), add_comm (negMulLog (F (insert j T)))]); rw [ha, hb]; dsimp [μA]; ring
    have htail : ∀ i ∈ A, μ (fun T => dPair (F T) (F (T ∆ {i}))) = (μA (fun T => dPair (F0 T) (F0 (T ∆ {i}))) + μA (fun T => dPair (F1 T) (F1 (T ∆ {i})))) / 2 := fun i hi => by
      rw [hsplit]; congr 1; congr 1; dsimp [μA, F1]; congr 1; refine Finset.sum_congr rfl fun T _ => ?_; have hij : j ≠ i := fun h => hj (h ▸ hi); have hcomm : (insert j T) ∆ {i} = insert j (T ∆ {i}) := by ext x; by_cases hxj : x = j <;> by_cases hxi : x = i <;> simp [Finset.mem_symmDiff, hxj, hxi, hij, hij.symm]
      rw [hcomm]
    rw [Finset.sum_insert hj, hhead, Finset.sum_congr rfl htail, ← Finset.sum_div, Finset.sum_add_distrib, hsplit F, hsplit (fun T => negMulLog (F T))]; have h0 := ih F0 hF0; have h1 := ih F1 hF1; dsimp [μA, F0, F1, dPair] at hpair h0 h1 ⊢; linarith
/-! #### Complex Exponential, Phase-Flow Derivative, & `Dfn` Helpers -/
private lemma expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by unfold expI; push_cast; rw [mul_add, Complex.exp_add]
private lemma expI_neg (x : ℝ) : expI (-x) = star (expI x) := by unfold expI; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
private lemma expI_re (x : ℝ) : (expI x).re = Real.cos x := by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
private lemma expI_norm (x : ℝ) : ‖expI x‖ = 1 := by unfold expI; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
private lemma expI_sq (x : ℝ) : expI x ^ 2 = expI (2 * x) := by rw [sq, ← expI_add]; congr 1; ring
private lemma unit_eq_expI {z : ℂ} (hz : ‖z‖ = 1) : z = expI z.arg := by have h := Complex.norm_mul_exp_arg_mul_I z; rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h; exact h.symm
private lemma addChar_star_eq_neg {G : Type} [AddCommGroup G] [Fintype G] (ψ : AddChar G ℂ) (x : G) : star (ψ x) = ψ (-x) := by have h1 : ψ x * ψ (-x) = 1 := (by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]); have h2 : ψ x * star (ψ x) = 1 := (by rw [Complex.star_def, Complex.mul_conj', AddChar.norm_apply]; norm_num); have hne : ψ x ≠ 0 := fun h => (by rw [h, zero_mul] at h1; exact zero_ne_one h1); exact mul_left_cancel₀ hne (h2.trans h1.symm)
private lemma Dfn_even (δ : ℝ) : Dfn (-δ) = Dfn δ := by unfold Dfn; simp; ring
private lemma Dfn_zero : Dfn 0 = 0 := by simp [Dfn]
private lemma Dfn_pi : Dfn π = 2 := by unfold Dfn; simp; ring
private lemma hasDerivAt_Dfn (δ : ℝ) : HasDerivAt Dfn ((Real.sin δ - δ * Real.cos δ) / 2) δ := by
  have h1 : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin δ) δ := ((hasDerivAt_const δ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos δ)).congr_deriv (by ring); have h2 : HasDerivAt (fun x => (x / 2) * Real.sin x) ((1 / 2) * Real.sin δ + (δ / 2) * Real.cos δ) δ := (((hasDerivAt_id' δ).div_const 2).fun_mul (Real.hasDerivAt_sin δ)).congr_deriv (by ring); exact (h1.fun_sub h2).congr_deriv (by ring)
private lemma sin_sub_mul_cos_nonneg {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ π) : 0 ≤ Real.sin v - v * Real.cos v := by
  let F : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t; have hmono : MonotoneOn F (Set.Icc 0 π) := monotoneOn_of_deriv_nonneg (convex_Icc 0 π) (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    (fun t _ => ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [interior_Icc] at ht; have hd : HasDerivAt F (t * Real.sin t) t := ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv (by ring); rw [hd.deriv]; exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le))
  have h := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hv0, hv1⟩ hv0; simpa [F] using h
private lemma Dfn_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π) : 0 ≤ Dfn δ := by
  have hmono : MonotoneOn Dfn (Set.Icc 0 π) := monotoneOn_of_deriv_nonneg (convex_Icc 0 π) ((continuous_const.sub Real.continuous_cos).sub ((continuous_id.div_const 2).mul Real.continuous_sin)).continuousOn
    (fun x _ => (hasDerivAt_Dfn x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; rw [(hasDerivAt_Dfn x).deriv]; linarith [sin_sub_mul_cos_nonneg hx.1.le hx.2.le])
  rw [← Dfn_zero]; exact hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
private lemma Dfn_le_linear {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π) : Dfn δ ≤ (2 / π) * δ := by
  have hd_eq : deriv Dfn = fun x => (Real.sin x - x * Real.cos x) / 2 := funext fun x => (hasDerivAt_Dfn x).deriv; have hd2 : ∀ x : ℝ, HasDerivAt (deriv Dfn) (x * Real.sin x / 2) x := fun x => by rw [hd_eq]; exact (((Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x))).div_const 2).congr_deriv (by ring)
  have hcv : ConvexOn ℝ (Set.Icc 0 π) Dfn := convexOn_of_deriv2_nonneg (convex_Icc 0 π) ((continuous_const.sub Real.continuous_cos).sub ((continuous_id.div_const 2).mul Real.continuous_sin)).continuousOn
    (fun x _ => (hasDerivAt_Dfn x).differentiableAt.differentiableWithinAt) (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; change 0 ≤ deriv (deriv Dfn) x; rw [(hd2 x).deriv]; exact div_nonneg (mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)) (by norm_num))
  have hpi : 0 < π := Real.pi_pos; have hcomb : (1 - δ / π) • (0 : ℝ) + (δ / π) • π = δ := (by simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hpi.ne']); have hc := hcv.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, hpi.le⟩) (show π ∈ Set.Icc 0 π from ⟨hpi.le, le_rfl⟩) (by rw [sub_nonneg, div_le_one hpi]; exact h1) (div_nonneg h0 hpi.le) (by ring : (1 - δ / π) + δ / π = 1)
  rw [hcomb, Dfn_zero, Dfn_pi] at hc; simp only [smul_eq_mul, mul_zero, zero_add] at hc; linarith [show δ / π * 2 = 2 / π * δ by ring]
private lemma mul_cos_le_sin {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ π / 2) : w * Real.cos w ≤ Real.sin w := by linarith [sin_sub_mul_cos_nonneg hw0 (by linarith [Real.pi_pos])]
private lemma sin_mul_cos_le_sq {w : ℝ} (hw : |w| ≤ π / 2) : w * Real.sin w * Real.cos w ≤ Real.sin w ^ 2 := by
  rcases le_or_gt 0 w with h0 | h0
  · have h1 : w ≤ π / 2 := (by rwa [abs_of_nonneg h0] at hw); have hsp : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]); have hm := mul_le_mul_of_nonneg_right (mul_cos_le_sin h0 h1) hsp; linarith
  · have h1 : -w ≤ π / 2 := (by rwa [abs_of_neg h0] at hw); have hsp : 0 ≤ Real.sin (-w) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have hm := mul_le_mul_of_nonneg_right (mul_cos_le_sin (by linarith) h1) hsp; simp only [Real.sin_neg, Real.cos_neg] at hm; linarith
private lemma sin_cot_antitone_pair {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π / 2) : v * Real.sin u * Real.cos v ≤ u * Real.cos u * Real.sin v := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos]); have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv_pos (by linarith [Real.pi_pos]); let F : ℝ → ℝ := fun w => w * Real.cos w / Real.sin w; have hanti : AntitoneOn F (Set.Icc u v) := antitoneOn_of_deriv_nonpos (convex_Icc u v)
      ((continuousOn_id.mul Real.continuous_cos.continuousOn).div Real.continuous_sin.continuousOn fun w hw => (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hu_pos hw.1) (by linarith [hw.2, Real.pi_pos])).ne')
      (fun w hw => by rw [interior_Icc] at hw; exact (((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w)).fun_div (Real.hasDerivAt_sin w) (Real.sin_pos_of_pos_of_lt_pi (lt_trans hu_pos hw.1) (by linarith [hw.2, Real.pi_pos])).ne').differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [interior_Icc] at hw; have hsw_pos : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi (lt_trans hu_pos hw.1) (by linarith [hw.2, Real.pi_pos]); have hd : HasDerivAt F ((Real.sin w * Real.cos w - w) / Real.sin w ^ 2) w := (((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w)).fun_div (Real.hasDerivAt_sin w) hsw_pos.ne').congr_deriv (by have hsq := Real.sin_sq_add_cos_sq w; field_simp [hsw_pos.ne']; linear_combination -w * hsq)
        rw [hd.deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _); have hsin2 : Real.sin (2 * w) ≤ 2 * w := Real.sin_le (by linarith [hu_pos, hw.1]); rw [Real.sin_two_mul] at hsin2; linarith)
    have hle := hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv; dsimp [F] at hle; rw [div_le_div_iff₀ hsv hsu] at hle; linarith
private lemma hd_cos_mul (t₀ d : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (s * d)) (-d * Real.sin (t₀ * d)) t₀ := by have h1 : HasDerivAt (fun s : ℝ => s * d) d t₀ := (by simpa using (hasDerivAt_id' t₀).mul_const d); exact h1.cos.congr_deriv (by ring)
private lemma hd_sin_mul (t₀ d : ℝ) : HasDerivAt (fun s : ℝ => Real.sin (s * d)) (d * Real.cos (t₀ * d)) t₀ := by have h1 : HasDerivAt (fun s : ℝ => s * d) d t₀ := (by simpa using (hasDerivAt_id' t₀).mul_const d); exact h1.sin.congr_deriv (by ring)
private lemma hasDerivAt_negMulLog_of_sq_bound {p : ℝ → ℝ} {t₀ p' : ℝ} (hp0 : ∀ t, 0 ≤ p t) (hp' : HasDerivAt p p' t₀) (hsq0 : p t₀ = 0 → ∃ C : ℝ, ∀ᶠ h in nhds (0 : ℝ), p (t₀ + h) ≤ C * |h| ^ 2) : HasDerivAt (fun t => negMulLog (p t)) (-(p' * (log (p t₀) + 1))) t₀ := by
  rcases (hp0 t₀).eq_or_lt with h0 | hpos
  · have hmin : IsLocalMin p t₀ := Filter.Eventually.of_forall fun t => by change p t₀ ≤ p t; rw [← h0]; exact hp0 t
    have hp'_eq : p' = 0 := hmin.hasDerivAt_eq_zero hp'; rw [hp'_eq, zero_mul, neg_zero, hasDerivAt_iff_isLittleO_nhds_zero]; obtain ⟨C, hC_ev⟩ := hsq0 h0.symm; set M := max (√(max C 0)) 1; have hM_pos : 0 < M := by positivity
    rw [Asymptotics.isLittleO_iff]; intro ε hε; have hsmall : ∀ᶠ h : ℝ in nhds 0, |h| ≤ min (1 / M ^ 2) ((ε / (4 * M ^ 2)) ^ 2) := Filter.mem_of_superset (Metric.ball_mem_nhds 0 (lt_min (div_pos one_pos (sq_pos_of_pos hM_pos)) (sq_pos_of_pos (div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hM_pos)))))) fun h hh => (by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh; exact le_of_lt hh); filter_upwards [hC_ev, hsmall] with h hCh hsm
    rw [← h0, negMulLog_zero, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]; set u := p (t₀ + h); have hu0 : 0 ≤ u := hp0 _; have hC_le : C ≤ M ^ 2 := (by have h1 : C ≤ max C 0 := le_max_left _ _; have h2 : √(max C 0) ≤ M := le_max_left _ _; have h3 := mul_self_le_mul_self (sqrt_nonneg _) h2; rw [← sq, ← sq, sq_sqrt (le_max_right C 0)] at h3; linarith); have hu_le : u ≤ M ^ 2 * |h| ^ 2 := hCh.trans (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
    have hMh_le1 : M * |h| ≤ 1 := (by have h1 : |h| ≤ 1 / M ^ 2 := hsm.trans (min_le_left _ _); have hM1 : 1 ≤ M := le_max_right _ _; have hm := mul_le_mul_of_nonneg_left h1 hM_pos.le; have hinv : M * (1 / M ^ 2) = 1 / M := (by field_simp [hM_pos.ne']); linarith [(div_le_one hM_pos).mpr hM1]); have hu1 : u ≤ 1 := hu_le.trans (by rw [← mul_pow]; nlinarith [mul_nonneg hM_pos.le (abs_nonneg h)]); have hnml_nn : 0 ≤ negMulLog u := by
      rcases hu0.eq_or_lt with h0' | hup
      · rw [← h0', negMulLog_zero]
      · unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hup.le (log_nonpos hup.le hu1))
    rw [abs_of_nonneg hnml_nn]; rcases hu0.eq_or_lt with h0' | hup
    · rw [← h0', negMulLog_zero]; positivity
    · set s := √(√u); have hs_pos : 0 < s := sqrt_pos.mpr (sqrt_pos.mpr hup)
      have hs4 : s ^ 4 = u := (by dsimp [s]; rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (sqrt_nonneg u), sq_sqrt hu0]); have hlog_u : -log u ≤ 4 / s := by have h1 := log_le_sub_one_of_pos (one_div_pos.mpr hs_pos); rw [one_div, log_inv] at h1; have h2 : log u = 4 * log s := (by rw [← hs4, log_pow]; norm_num); rw [div_eq_mul_inv]; linarith
      have hnml_le : negMulLog u ≤ 4 * s ^ 3 := (by unfold negMulLog; have hm := mul_le_mul_of_nonneg_left hlog_u hup.le; have hsimp : u * (4 / s) = 4 * s ^ 3 := (by rw [← hs4]; field_simp [hs_pos.ne']); linarith); have hs_le : s ≤ √(M * |h|) := sqrt_le_sqrt (by rw [← sqrt_sq (by positivity : 0 ≤ M * |h|)]; exact sqrt_le_sqrt (by rw [mul_pow]; exact hu_le))
      have hs3_le : s ^ 3 ≤ (M * |h|) * √(M * |h|) := calc s ^ 3 ≤ √(M * |h|) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
        _ = √(M * |h|) ^ 2 * √(M * |h|) := by ring
        _ = (M * |h|) * √(M * |h|) := by rw [sq_sqrt (by positivity)]
      have hsqrt_le : √(M * |h|) ≤ ε / (4 * M) := by
        have h2 : |h| ≤ (ε / (4 * M ^ 2)) ^ 2 := hsm.trans (min_le_right _ _); have hM1 : 1 ≤ M := le_max_right _ _; have h3 : M * |h| ≤ (ε / (4 * M)) ^ 2 := by have hm := mul_le_mul_of_nonneg_left h2 hM_pos.le; have hcomp : M * (ε / (4 * M ^ 2)) ^ 2 ≤ (ε / (4 * M)) ^ 2 := (by have heq : M * (ε / (4 * M ^ 2)) ^ 2 = (1 / M) * (ε / (4 * M)) ^ 2 := (by field_simp [hM_pos.ne']); rw [heq]; exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hM_pos).mpr hM1)); linarith
        rw [← sqrt_sq (by positivity : 0 ≤ ε / (4 * M))]; exact sqrt_le_sqrt h3
      calc negMulLog u ≤ 4 * ((M * |h|) * √(M * |h|)) := by linarith
        _ ≤ 4 * ((M * |h|) * (ε / (4 * M))) := by gcongr
        _ = ε * |h| := by field_simp [hM_pos.ne']
  · have hfn : (fun t => negMulLog (p t)) = fun t => -(p t * log (p t)) := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact (hp'.fun_mul (hp'.log hpos.ne')).neg.congr_deriv (by field_simp [hpos.ne'])
private lemma sq_bound_of_norm_sq {z : ℝ → ℂ} {z' : ℂ} {t₀ : ℝ} (hz : HasDerivAt z z' t₀) (h0 : ‖z t₀‖ ^ 2 = 0) : ∃ C : ℝ, ∀ᶠ h in nhds (0 : ℝ), ‖z (t₀ + h)‖ ^ 2 ≤ C * |h| ^ 2 := by
  have hz0 : z t₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0); have hbigO : (fun h : ℝ => z (t₀ + h)) =O[nhds 0] (fun h : ℝ => h) := by
    have h1 := hz.isBigO_sub; rw [hz0] at h1; simp only [sub_zero] at h1; have htend : Filter.Tendsto (fun h : ℝ => t₀ + h) (nhds 0) (nhds t₀) := (by have hc : ContinuousAt (fun h : ℝ => t₀ + h) 0 := (continuous_const.add continuous_id).continuousAt; simpa using hc.tendsto); simpa [Function.comp_def, add_sub_cancel_left] using h1.comp_tendsto htend
  obtain ⟨C, hC⟩ := hbigO.bound; refine ⟨max C 0 ^ 2, hC.mono fun h hh => ?_⟩; have h1 : ‖z (t₀ + h)‖ ≤ max C 0 * |h| := (by rw [Real.norm_eq_abs] at hh; exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))); rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
private lemma hasDerivAt_expI_mul (t₀ φ : ℝ) : HasDerivAt (fun s : ℝ => expI (s * φ)) (Complex.I * (φ : ℂ) * expI (t₀ * φ)) t₀ := by have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((s * φ : ℝ) : ℂ)) (Complex.I * (φ : ℂ)) t₀ := (by have hr : HasDerivAt (fun s : ℝ => s * φ) φ t₀ := (by simpa using (hasDerivAt_id' t₀).mul_const φ); simpa [mul_comm] using (hr.ofReal_comp).const_mul Complex.I); exact (h1.cexp).congr_deriv (by unfold expI; ring)
private lemma expI_lincomb_sq_bound {α : Type} [Fintype α] (c : ℂ) (φ : α → ℝ) (w : α → ℂ) (h0 : ‖c * ∑ x : α, expI (1 * φ x) * w x‖ ^ 2 = 0) : ∃ C : ℝ, ∀ᶠ h in nhds (0 : ℝ), ‖c * ∑ x : α, expI ((1 + h) * φ x) * w x‖ ^ 2 ≤ C * |h| ^ 2 := by
  have hexp_im : ∀ θ : ℝ, (expI θ).im = Real.sin θ := fun θ => (by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]); have hsin_sq_le : ∀ u : ℝ, Real.sin u ^ 2 ≤ u ^ 2 := fun u => by
    rcases le_or_gt |u| π with hle | hgt
    · rcases le_or_gt 0 u with hu | hu
      · have h1 := Real.sin_le hu; have h2 := Real.sin_nonneg_of_nonneg_of_le_pi hu (by rwa [abs_of_nonneg hu] at hle); nlinarith only [h1, h2]
      · have h1 := Real.sin_le (show 0 ≤ -u by linarith only [hu]); have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -u by linarith only [hu]) (by rwa [abs_of_neg hu] at hle); rw [Real.sin_neg] at h1 h2; nlinarith only [h1, h2]
    · have h1 : Real.sin u ^ 2 ≤ 1 := (by nlinarith only [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]); have h2 : 1 ≤ |u| := (by linarith only [hgt, Real.pi_gt_three]); rw [← sq_abs u]; nlinarith only [h1, h2]
  have hnorm_sub : ∀ θ : ℝ, ‖expI θ - 1‖ ≤ |θ| := fun θ => by
    rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, expI_re, hexp_im]; have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by have h := Real.cos_add (θ / 2) (θ / 2); rw [show θ / 2 + θ / 2 = θ by ring] at h; linarith only [h, Real.sin_sq_add_cos_sq (θ / 2)]
    have h1 : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ = 4 * Real.sin (θ / 2) ^ 2 := (by nlinarith only [Real.sin_sq_add_cos_sq θ, hcos]); linarith only [h1, hsin_sq_le (θ / 2)]
  have hz0 : c * ∑ x : α, expI (1 * φ x) * w x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0); let M := ‖c‖ * ∑ x : α, |φ x| * ‖w x‖; refine ⟨M ^ 2, Filter.Eventually.of_forall fun h => ?_⟩
  have hdiff : c * ∑ x : α, expI ((1 + h) * φ x) * w x = c * ∑ x : α, (expI (h * φ x) - 1) * (expI (1 * φ x) * w x) := (by rw [← sub_zero (c * ∑ x : α, expI ((1 + h) * φ x) * w x), ← hz0, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [show (1 + h) * φ x = h * φ x + 1 * φ x by ring, expI_add]; ring); have hle : ‖c * ∑ x : α, expI ((1 + h) * φ x) * w x‖ ≤ M * |h| := by
    rw [hdiff, norm_mul]
    calc ‖c‖ * ‖∑ x : α, (expI (h * φ x) - 1) * (expI (1 * φ x) * w x)‖
        ≤ ‖c‖ * ∑ x : α, ‖(expI (h * φ x) - 1) * (expI (1 * φ x) * w x)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖c‖ * ∑ x : α, (|h| * |φ x|) * ‖w x‖ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => by
          rw [norm_mul, norm_mul, expI_norm, one_mul, ← abs_mul]; exact mul_le_mul_of_nonneg_right (hnorm_sub (h * φ x)) (norm_nonneg _)) (norm_nonneg _)
      _ = M * |h| := by dsimp [M]; rw [mul_assoc, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun x _ => by ring
  rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
private lemma log_le_div_e {x : ℝ} (hx : 0 < x) : log x ≤ x / exp 1 := by have he : 0 < exp 1 := exp_pos 1; have h := log_le_sub_one_of_pos (div_pos hx he); rw [log_div hx.ne' he.ne', log_exp] at h; linarith
private lemma negMulLog_le_inv_e {u : ℝ} (hu : 0 ≤ u) : negMulLog u ≤ exp (-1) := by
  rcases hu.eq_or_lt with rfl | hup
  · rw [negMulLog_zero]; exact (exp_pos _).le
  · have h := log_le_div_e (one_div_pos.mpr hup); rw [one_div, log_inv] at h; have hm := mul_le_mul_of_nonneg_left h hup.le; rw [exp_neg]; have hsimp : u * (u⁻¹ / exp 1) = (exp 1)⁻¹ := (by field_simp [hup.ne', (exp_pos 1).ne']); unfold negMulLog; linarith
/-! ### Part 1: Theorem 1 (`P69-2C`, `P69-2A`, `P69-2D` — Abelian Full-Circle Squaring, Purely Analytic `|G| = 4`, & `Ω_2` Mixtures / 2-Bit Marginals) -/
private noncomputable def fG {G : Type} [AddCommGroup G] [Fintype G] (u : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, u x * star (χ x)
private noncomputable def entG {G : Type} [AddCommGroup G] [Fintype G] (u : G → ℂ) : ℝ :=
  ∑ χ : AddChar G ℂ, negMulLog (‖fG u χ‖ ^ 2)
private lemma addChar_parseval {G : Type} [AddCommGroup G] [Fintype G] (u : G → ℂ) : ∑ χ : AddChar G ℂ, ‖fG u χ‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖u x‖ ^ 2 := by
  classical
  set N : ℝ := (Fintype.card G : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos; have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'; have hN_eq : (Fintype.card G : ℂ) = (N : ℂ) := (Complex.ofReal_natCast (Fintype.card G)).symm; have hC : ((∑ χ : AddChar G ℂ, ‖fG u χ‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ)⁻¹) * ∑ x : G, ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; have hterm : ∀ χ : AddChar G ℂ, ((‖fG u χ‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ 2 * ∑ x : G, ∑ y : G, (u x * star (u y)) * χ (y - x) := fun χ => by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; unfold fG; rw [hN_eq]; rw [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum]
      calc ((N : ℂ)⁻¹ * ∑ x, u x * star (χ x)) * ((N : ℂ)⁻¹ * ∑ y, star (u y * star (χ y)))
          = ((N : ℂ)⁻¹) ^ 2 * ((∑ x, u x * star (χ x)) * (∑ y, star (u y) * χ y)) := by have hy : ∑ y : G, star (u y * star (χ y)) = ∑ y : G, star (u y) * χ y := Finset.sum_congr rfl fun y _ => (by rw [star_mul', star_star]); rw [hy]; ring
        _ = ((N : ℂ)⁻¹) ^ 2 * ∑ x, ∑ y, (u x * star (u y)) * χ (y - x) := by congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; rw [addChar_star_eq_neg, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]; have hswap : ∑ x : G, ∑ χ : AddChar G ℂ, ∑ y : G, (u x * star (u y)) * χ (y - x) = ∑ x : G, ∑ y : G, (u x * star (u y)) * ∑ χ : AddChar G ℂ, χ (y - x) := Finset.sum_congr rfl fun x _ => (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm); rw [hswap]; simp_rw [AddChar.sum_apply_eq_ite, hN_eq]
    have hinner : ∀ x : G, ∑ y : G, (u x * star (u y)) * (if y - x = 0 then (N : ℂ) else 0) = (N : ℂ) * ((‖u x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      have h1 : ∀ y : G, (u x * star (u y)) * (if y - x = 0 then (N : ℂ) else 0) = if y = x then (N : ℂ) * ((‖u x‖ ^ 2 : ℝ) : ℂ) else 0 := fun y => by
        by_cases h : y = x
        · subst h; rw [sub_self, if_pos rfl, if_pos rfl, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; ring
        · rw [if_neg (sub_ne_zero.mpr h), if_neg h, mul_zero]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun x _ => hinner x, ← Finset.mul_sum]; field_simp [hN_ne]
  have hre := congrArg Complex.re hC; simp only [Complex.ofReal_re] at hre; rw [hre]; rw [Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]; exact congrArg _ (Finset.sum_congr rfl fun x _ => Complex.ofReal_re _)
private lemma addChar_sum_ne_zero {G : Type} [AddCommGroup G] [Fintype G] {χ : AddChar G ℂ} (hχ : χ ≠ 0) : ∑ x : G, star (χ x) = 0 := by
  have hex : ∃ a : G, χ a ≠ 1 := (by by_contra hall; push Not at hall; exact hχ (by ext x; simp [hall x])); obtain ⟨a, ha⟩ := hex; set S := ∑ x : G, star (χ x); have hshift : star (χ a) * S = S := by dsimp [S]; rw [Finset.mul_sum]; have h1 : ∀ x : G, star (χ a) * star (χ x) = star (χ (a + x)) := fun x => (by rw [AddChar.map_add_eq_mul, star_mul']); exact (Finset.sum_congr rfl fun x _ => h1 x).trans (Equiv.sum_comp (Equiv.addLeft a) (fun x => star (χ x)))
  have hne : star (χ a) - 1 ≠ 0 := (by intro h; apply ha; have h1 : star (χ a) = 1 := sub_eq_zero.mp h; have := congrArg star h1; simpa using this); have hmul : (star (χ a) - 1) * S = 0 := (by linear_combination hshift); exact (mul_eq_zero.mp hmul).resolve_left hne
private lemma entG_mul_const {G : Type} [AddCommGroup G] [Fintype G] (c : ℂ) (hc : ‖c‖ = 1) (u : G → ℂ) : entG (fun x => c * u x) = entG u := by
  unfold entG; refine Finset.sum_congr rfl fun χ _ => ?_; congr 2; unfold fG; have h1 : (Fintype.card G : ℂ)⁻¹ * ∑ x : G, c * u x * star (χ x) = c * ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, u x * star (χ x)) := by
    have : ∑ x : G, c * u x * star (χ x) = c * ∑ x : G, u x * star (χ x) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]; ring
  rw [h1, norm_mul, hc, one_mul]
private lemma entG_conj {G : Type} [AddCommGroup G] [Fintype G] (u : G → ℂ) : entG (fun x => star (u x)) = entG u := by
  unfold entG; rw [← Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun χ => negMulLog (‖fG u χ‖ ^ 2))]; refine Finset.sum_congr rfl fun χ _ => ?_; congr 2; unfold fG
  have h1 : ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, star (u x) * star (χ x)‖ = ‖star ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, u x * star ((-χ) x))‖ := (by congr 1; rw [star_mul', star_inv₀, Complex.star_def, map_natCast, ← Complex.star_def, star_sum]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [star_mul', star_star, AddChar.neg_apply, ← addChar_star_eq_neg, mul_comm]); rw [h1, norm_star]; rfl
private lemma entG_mul_char {G : Type} [AddCommGroup G] [Fintype G] (η : AddChar G ℂ) (u : G → ℂ) : entG (fun x => η x * u x) = entG u := by unfold entG; rw [← Equiv.sum_comp (Equiv.addRight (-η)) (fun χ => negMulLog (‖fG u χ‖ ^ 2))]; refine Finset.sum_congr rfl fun χ _ => ?_; congr 3; unfold fG; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Equiv.coe_addRight, AddChar.add_apply, AddChar.neg_apply, star_mul', addChar_star_eq_neg η (-x), neg_neg]; ring
private lemma entG_addEquiv {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] (e : G ≃+ H) (u : H → ℂ) : entG (u ∘ e) = entG u := by
  let eC : AddChar H ℂ ≃ AddChar G ℂ :=
    { toFun := fun χ => χ.compAddMonoidHom e.toAddMonoidHom
      invFun := fun ψ => ψ.compAddMonoidHom e.symm.toAddMonoidHom
      left_inv := fun χ => by ext y; simp
      right_inv := fun ψ => by ext x; simp }
  unfold entG; rw [← Equiv.sum_comp eC]; refine Finset.sum_congr rfl fun χ _ => ?_; congr 3; unfold fG; rw [Fintype.card_congr e.toEquiv]; congr 1; exact Equiv.sum_comp e.toEquiv (fun y => u y * star (χ y))
/-! #### Part 1A: Universal 2-Valued Full-Circle Squaring (`P69-2C`) -/
private lemma hV_symm_le {x V : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) : negMulLog (1 - x * V) - x * V * log x ≤ negMulLog (1 - (1 - x) * V) - (1 - x) * V * log (1 - x) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [negMulLog]; rcases hV1.eq_or_lt with rfl | hVlt
    · simp
    · have hlog : log (1 - V) ≤ 0 := log_nonpos (by linarith) (by linarith); nlinarith
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · norm_num
  let F : ℝ → ℝ := fun t => (negMulLog (1 - (1 - x) * t) - (1 - x) * t * log (1 - x)) - (negMulLog (1 - x * t) - x * t * log x); have hF0 : F 0 = 0 := (by simp [F, negMulLog]); have hF1 : F 1 = 0 := (by dsimp [F, negMulLog]; rw [show 1 - (1 - x) * 1 = x by ring, show 1 - x * 1 = 1 - x by ring]; ring); have hcont : ContinuousOn F (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ => negMulLog (1 - (1 - x) * t)) (Set.Icc 0 1) := continuous_negMulLog.continuousOn.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ _ => Set.mem_univ _; have h2' : ContinuousOn (fun t : ℝ => negMulLog (1 - x * t)) (Set.Icc 0 1) := continuous_negMulLog.continuousOn.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun _ _ => Set.mem_univ _
    exact (h1.sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)).sub (h2'.sub ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
  let dF : ℝ → ℝ := fun t => (1 - x) * log ((1 - (1 - x) * t) / (1 - x)) - x * log ((1 - x * t) / x) + (1 - 2 * x); have hd1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (dF t) t := fun t ht => by
    have hp1 : 0 < 1 - (1 - x) * t := (by nlinarith [ht.1, ht.2]); have hp2 : 0 < 1 - x * t := (by nlinarith [ht.1, ht.2]); have ha1 : HasDerivAt (fun u => 1 - (1 - x) * u) (-(1 - x)) t := (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (1 - x))); have ha2 : HasDerivAt (fun u => 1 - x * u) (-x) t := by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul x)
    have hl1 : HasDerivAt (fun u => negMulLog (1 - (1 - x) * u)) ((1 - x) * (log (1 - (1 - x) * t) + 1)) t := by have hfn : (fun u => negMulLog (1 - (1 - x) * u)) = fun u => -((1 - (1 - x) * u) * log (1 - (1 - x) * u)) := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact (ha1.fun_mul (ha1.log hp1.ne')).neg.congr_deriv (by field_simp [hp1.ne']; ring)
    have hl2 : HasDerivAt (fun u => negMulLog (1 - x * u)) (x * (log (1 - x * t) + 1)) t := by have hfn : (fun u => negMulLog (1 - x * u)) = fun u => -((1 - x * u) * log (1 - x * u)) := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact (ha2.fun_mul (ha2.log hp2.ne')).neg.congr_deriv (by field_simp [hp2.ne']; ring)
    have hc1 : HasDerivAt (fun u => (1 - x) * u * log (1 - x)) ((1 - x) * log (1 - x)) t := (by simpa using (((hasDerivAt_id' t).const_mul (1 - x)).mul_const (log (1 - x)))); have hc2 : HasDerivAt (fun u => x * u * log x) (x * log x) t := (by simpa using (((hasDerivAt_id' t).const_mul x).mul_const (log x))); exact ((hl1.fun_sub hc1).fun_sub (hl2.fun_sub hc2)).congr_deriv (by dsimp [dF]; rw [log_div hp1.ne' (by linarith : 1 - x ≠ 0), log_div hp2.ne' hx_pos.ne']; ring)
  have hanti : AntitoneOn dF (Set.Ioo 0 1) := by
    have hd2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt dF (-(1 - 2 * x) * (1 - x * (1 - x) * t) / ((1 - (1 - x) * t) * (1 - x * t))) t := fun t ht => by
      have hp1 : 0 < 1 - (1 - x) * t := (by nlinarith [ht.1, ht.2]); have hp2 : 0 < 1 - x * t := (by nlinarith [ht.1, ht.2]); have ha1 : HasDerivAt (fun u => (1 - (1 - x) * u) / (1 - x)) (-1) t := (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (1 - x))).div_const (1 - x)).congr_deriv (by field_simp [(by linarith : 1 - x ≠ 0)]; ring)
      have ha2 : HasDerivAt (fun u => (1 - x * u) / x) (-1) t := (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul x)).div_const x).congr_deriv (by field_simp [hx_pos.ne']; ring); have hq1 : (1 - (1 - x) * t) / (1 - x) ≠ 0 := div_ne_zero hp1.ne' (by linarith); have hq2 : (1 - x * t) / x ≠ 0 := div_ne_zero hp2.ne' hx_pos.ne'
      exact ((((ha1.log hq1).const_mul (1 - x)).fun_sub ((ha2.log hq2).const_mul x)).add_const (1 - 2 * x)).congr_deriv (by field_simp [hp1.ne', hp2.ne', (by linarith : 1 - x ≠ 0), hx_pos.ne']; ring)
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd2 t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht; rw [(hd2 t ht).deriv]; have hnum : 0 ≤ (1 - 2 * x) * (1 - x * (1 - x) * t) := mul_nonneg (by linarith) (by nlinarith [ht.1, ht.2, mul_nonneg hx_pos.le (show 0 ≤ 1 - x by linarith)]); have hden : 0 < (1 - (1 - x) * t) * (1 - x * t) := mul_pos (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2]); exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) F := concaveOn_Icc_of_antitoneOn_deriv zero_le_one hcont hd1 hanti; have hc := hconc.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr hV1) hV0 (by ring); simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hF0, hF1, add_zero] at hc; dsimp [F] at hc; linarith
private lemma hV_sq_le_four {s V : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hV0 : 0 ≤ V) (hV1 : V ≤ 1) : negMulLog (1 - 4 * s * (1 - s) * V) - 4 * s * (1 - s) * V * log (4 * s * (1 - s)) ≤ 4 * (negMulLog (1 - s * V) - s * V * log s) := by
  suffices hhalf : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → negMulLog (1 - 4 * x * (1 - x) * V) - 4 * x * (1 - x) * V * log (4 * x * (1 - x)) ≤ 4 * (negMulLog (1 - x * V) - x * V * log x) by
    rcases le_total s (1 / 2) with hle | hge
    · exact hhalf s hs0 hle
    · have h1 := hhalf (1 - s) (by linarith) (by linarith); have h2 := hV_symm_le (x := 1 - s) (V := V) (by linarith) (by linarith) hV0 hV1; have hsym : 4 * (1 - s) * (1 - (1 - s)) = 4 * s * (1 - s) := (by ring); rw [hsym] at h1; rw [sub_sub_cancel] at h2; linarith
  intro x hx0 hx1
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [negMulLog]
  rcases hV0.eq_or_lt with rfl | hV_pos
  · simp [negMulLog]
  let θ : ℝ := 2 * Real.arcsin (√x); have hsqx0 : 0 < √x := sqrt_pos.mpr hx_pos; have hsqx1 : √x ≤ √(1 / 2) := sqrt_le_sqrt hx1; have hθ0 : 0 < θ := (by dsimp [θ]; linarith [Real.arcsin_pos.mpr hsqx0]); have hθ_half : θ ≤ π / 2 := by
    have harc : Real.arcsin (√x) ≤ π / 4 := (by have hsin : √(1 / 2) = Real.sin (π / 4) := (by rw [Real.sin_pi_div_four, one_div, sqrt_inv, ← one_div, div_eq_div_iff (sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]); rw [← Real.arcsin_sin (x := π / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), ← hsin]; exact Real.arcsin_le_arcsin hsqx1); dsimp [θ]; linarith
  have hsin1 : Real.sin (θ / 2) ^ 2 = x := (by dsimp [θ]; rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arcsin (by linarith) (by have : √x ≤ 1 := sqrt_le_one.mpr (by linarith); exact this), sq_sqrt hx0]); have hsin2 : Real.sin θ ^ 2 = 4 * x * (1 - x) := by
    have hcos : Real.cos (θ / 2) ^ 2 = 1 - x := (by linarith [Real.sin_sq_add_cos_sq (θ / 2), hsin1]); have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := (by rw [← Real.sin_two_mul, mul_div_cancel₀ _ (by norm_num)]); rw [h2, mul_pow, mul_pow, hsin1, hcos]; ring
  let sf : ℝ → ℝ := fun t => Real.sin (t * (θ / 2)) ^ 2; let kf : ℝ → ℝ := fun t => (negMulLog (1 - sf t * V) - sf t * V * log (sf t)) / t ^ 2; have hsf_pos : ∀ t ∈ Set.Icc (1 : ℝ) 2, 0 < sf t := fun t ht => (by dsimp [sf]; exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2, Real.pi_pos]))); have hsf_le1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, sf t ≤ 1 := fun t _ => by dsimp [sf]; nlinarith [Real.sin_sq_add_cos_sq (t * (θ / 2))]
  have h1m_pos : ∀ t ∈ Set.Ioo (1 : ℝ) 2, 0 < 1 - sf t * V := fun t ht => by
    have hlt : sf t < 1 := by
      dsimp [sf]; have hsin_lt : Real.sin (t * (θ / 2)) < 1 := by have harg : t * (θ / 2) < π / 2 := (by nlinarith [ht.2, hθ_half]); have hcos_pos : 0 < Real.cos (t * (θ / 2)) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1, Real.pi_pos], harg⟩; nlinarith [Real.sin_sq_add_cos_sq (t * (θ / 2)), sq_pos_of_pos hcos_pos]
      have hsin_nn : 0 ≤ Real.sin (t * (θ / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1]) (by nlinarith [ht.2, hθ_half]); nlinarith
    nlinarith
  have hcont : ContinuousOn kf (Set.Icc 1 2) := by
    have hsf_c : Continuous sf := (Real.continuous_sin.comp (continuous_id.mul continuous_const)).pow 2; have hnum : ContinuousOn (fun t => negMulLog (1 - sf t * V) - sf t * V * log (sf t)) (Set.Icc 1 2) := (continuous_negMulLog.continuousOn.comp (continuousOn_const.sub (hsf_c.continuousOn.mul continuousOn_const)) fun _ _ => Set.mem_univ _).sub
        ((hsf_c.continuousOn.mul continuousOn_const).mul (continuousOn_log.comp hsf_c.continuousOn fun t ht => (hsf_pos t ht).ne'))
    exact hnum.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])
  have hanti : AntitoneOn kf (Set.Icc 1 2) := by
    have hderiv : ∀ t ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt kf
        (-((2 * (1 - sf t * V) + t * (θ / 2 * Real.sin (t * θ)) * V) * (-log (1 - sf t * V)) + Dfn (t * θ) * V * (-log (sf t))) / t ^ 3) t := fun t ht => by
      have ht0 : 0 < t := (by linarith [ht.1]); have hsf0 := hsf_pos t ⟨ht.1.le, ht.2.le⟩; have h1m := h1m_pos t ht
      have hds : HasDerivAt sf (θ / 2 * Real.sin (t * θ)) t := ((hd_sin_mul t (θ / 2)).pow 2).congr_deriv (by
        have hs2 := Real.sin_two_mul (t * (θ / 2)); rw [show 2 * (t * (θ / 2)) = t * θ by ring] at hs2
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; linear_combination -(θ / 2) * hs2)
      have hd_1m : HasDerivAt (fun u => 1 - sf u * V) (-(θ / 2 * Real.sin (t * θ) * V)) t := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hds.mul_const V)).congr_deriv (by ring); have hd_nml : HasDerivAt (fun u => negMulLog (1 - sf u * V)) (θ / 2 * Real.sin (t * θ) * V * (log (1 - sf t * V) + 1)) t := by
        have hfn : (fun u => negMulLog (1 - sf u * V)) = fun u => -((1 - sf u * V) * log (1 - sf u * V)) := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact (hd_1m.fun_mul (hd_1m.log h1m.ne')).neg.congr_deriv (by rw [mul_div_cancel₀ _ h1m.ne']; ring)
      have hd_sl : HasDerivAt (fun u => sf u * V * log (sf u)) (θ / 2 * Real.sin (t * θ) * V * (log (sf t) + 1)) t := ((hds.mul_const V).fun_mul (hds.log hsf0.ne')).congr_deriv (by rw [mul_comm (sf t) V, mul_assoc V (sf t), mul_div_cancel₀ _ hsf0.ne']; ring); have hd_num : HasDerivAt (fun u => negMulLog (1 - sf u * V) - sf u * V * log (sf u))
          (θ / 2 * Real.sin (t * θ) * V * (log (1 - sf t * V) - log (sf t))) t := (hd_nml.fun_sub hd_sl).congr_deriv (by ring)
      refine (hd_num.fun_div ((hasDerivAt_pow 2 t).congr_deriv (by norm_num : ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t)) (pow_ne_zero 2 ht0.ne')).congr_deriv ?_
      have hD_eq : Dfn (t * θ) = 2 * sf t - t * (θ / 2 * Real.sin (t * θ)) := (by unfold Dfn; dsimp [sf]; have hc := Real.cos_two_mul (t * (θ / 2)); rw [show 2 * (t * (θ / 2)) = t * θ by ring] at hc; have hsq := Real.sin_sq_add_cos_sq (t * (θ / 2)); linarith); unfold negMulLog; rw [hD_eq]; field_simp [ht0.ne']; ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 2) hcont
      (fun t ht => by rw [interior_Icc] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt)
      fun t ht => by
        rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]; have ht0 : 0 < t := by linarith [ht.1]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg ht0.le 3)
        have htθ0 : 0 ≤ t * θ := (by nlinarith [ht.1]); have htθ1 : t * θ ≤ π := (by nlinarith [ht.2, hθ_half]); have h1m_le : 1 - sf t * V ≤ 1 := (by nlinarith [hsf_pos t ⟨ht.1.le, ht.2.le⟩]); have hlog1 : 0 ≤ -log (1 - sf t * V) := neg_nonneg.mpr (log_nonpos (h1m_pos t ht).le h1m_le); have hlog2 : 0 ≤ -log (sf t) := neg_nonneg.mpr (log_nonpos (hsf_pos t ⟨ht.1.le, ht.2.le⟩).le (hsf_le1 t ⟨ht.1.le, ht.2.le⟩))
        have hsin_nn : 0 ≤ Real.sin (t * θ) := Real.sin_nonneg_of_nonneg_of_le_pi htθ0 htθ1; have hD_nn : 0 ≤ Dfn (t * θ) := Dfn_nonneg htθ0 htθ1; have hterm1 : 0 ≤ (2 * (1 - sf t * V) + t * (θ / 2 * Real.sin (t * θ)) * V) * (-log (1 - sf t * V)) := mul_nonneg (add_nonneg (by linarith [h1m_pos t ht]) (by positivity)) hlog1; have hterm2 : 0 ≤ Dfn (t * θ) * V * (-log (sf t)) := (by positivity); linarith
  have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) ≤ 2); dsimp [kf, sf] at hle; rw [one_mul, hsin1, show 2 * (θ / 2) = θ by ring, hsin2] at hle; norm_num at hle; linarith
private theorem thm1_two_valued_squaring (G : Type) [AddCommGroup G] [Fintype G] (u : G → ℂ) (hu1 : ∀ x, ‖u x‖ = 1) (h2v : ∃ a b, ∀ x, u x = a ∨ u x = b) : entG (u ^ 2) ≤ 4 * entG u := by
  classical
  obtain ⟨a, b, hab⟩ := h2v; have hneG : Nonempty G := ⟨0⟩; by_cases hconst : ∀ x : G, u x = u 0
  · have ha : ‖u 0‖ = 1 := hu1 0
    have h1 : ∀ y : G → ℂ, (∀ x, y x = y 0) → ‖y 0‖ = 1 → entG y = 0 := fun y hy hy1 => by
      unfold entG; refine Finset.sum_eq_zero fun χ _ => ?_; by_cases hχ : χ = 0
      · subst hχ; unfold fG; simp_rw [hy]; simp only [AddChar.zero_apply, star_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero; rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul, hy1, one_pow, negMulLog_one]
      · unfold fG; simp_rw [hy, ← Finset.mul_sum, addChar_sum_ne_zero hχ, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), negMulLog_zero]
    rw [h1 (u ^ 2) (fun x => by simp [Pi.pow_apply, hconst x]) (by simp [Pi.pow_apply, ha]), h1 u hconst ha, mul_zero]
  · push Not at hconst; obtain ⟨x0, hx0⟩ := hconst
    have ha1 : ‖a‖ = 1 := by
      rcases hab 0 with h | h
      · rw [← h]; exact hu1 0
      · rcases hab x0 with h' | h'
        · rw [← h']; exact hu1 x0
        · exact (hx0 (h'.trans h.symm)).elim
    have hb1 : ‖b‖ = 1 := by
      rcases hab 0 with h | h
      · rcases hab x0 with h' | h'
        · exact (hx0 (h'.trans h.symm)).elim
        · rw [← h']; exact hu1 x0
      · rw [← h]; exact hu1 0
    let c := star a; have hc1 : ‖c‖ = 1 := (by simp [c, ha1]); have hca : c * a = 1 := (by dsimp [c]; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha1]; norm_num); let v : G → ℂ := fun x => c * u x; let w : ℂ := c * b; have hw1 : ‖w‖ = 1 := (by dsimp [w]; rw [norm_mul, hc1, hb1, one_mul]); have hv_eq : ∀ x, v x = 1 ∨ v x = w := fun x => by
      rcases hab x with h | h
      · left; dsimp [v]; rw [h, hca]
      · right; dsimp [v, w]; rw [h]
    have hsq_eq : (fun x => c ^ 2 * (u ^ 2) x) = v ^ 2 := funext fun x => (by simp only [v, Pi.pow_apply]; ring); rw [← entG_mul_const c hc1 u, ← entG_mul_const (c ^ 2) (by rw [norm_pow, hc1, one_pow]) (u ^ 2), hsq_eq]; have hmain : ∀ (θ : ℝ), 0 ≤ θ → θ ≤ π → ∀ (y : G → ℂ), (∀ x, y x = 1 ∨ y x = expI θ) → entG (y ^ 2) ≤ 4 * entG y := fun θ hθ0 hθ1 y hy => by
      let g : G → ℂ := fun x => if y x = 1 then 1 else -1; have hg_norm : ∀ x, ‖g x‖ = 1 := fun x => by dsimp [g]; split_ifs <;> simp
      have hpg : ∑ χ : AddChar G ℂ, ‖fG g χ‖ ^ 2 = 1 := (by rw [addChar_parseval]; simp_rw [hg_norm, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'); have hform : ∀ (α : ℝ) (z : G → ℂ), (∀ x, z x = if y x = 1 then 1 else expI α) →
          let s := Real.sin (α / 2) ^ 2; let V := 1 - ‖fG g 0‖ ^ 2; entG z = s * (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), negMulLog (‖fG g χ‖ ^ 2)) + (negMulLog (1 - s * V) - s * V * log s) := fun α z hz => by
        intro s V; have hlin : ∀ x, z x = ((1 + expI α) / 2) + ((1 - expI α) / 2) * g x := fun x => by rw [hz x]; dsimp [g]; split_ifs <;> ring
        have hcoef_norm : ‖(1 - expI α) / 2‖ ^ 2 = s := by
          have h1 : ‖1 - expI α‖ ^ 2 = 4 * s := by
            have hC : ((‖1 - expI α‖ ^ 2 : ℝ) : ℂ) = (1 - expI α) * star (1 - expI α) := (by rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]); have hre := congrArg Complex.re hC; simp only [Complex.ofReal_re] at hre; rw [hre]; have hmul : (1 - expI α) * star (1 - expI α) = 2 - expI α - expI (-α) := by rw [star_sub, star_one, ← expI_neg]; ring_nf; rw [← expI_add, add_neg_cancel, show expI 0 = 1 by simp [expI]]; ring
            rw [hmul, Complex.sub_re, Complex.sub_re, Complex.re_ofNat, expI_re, expI_re, Real.cos_neg]; dsimp [s]; have hc := Real.cos_two_mul (α / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hc; linarith [Real.sin_sq_add_cos_sq (α / 2)]
          rw [norm_div, Complex.norm_ofNat, div_pow, h1]; norm_num
        have hnz : ∀ χ ≠ (0 : AddChar G ℂ), ‖fG z χ‖ ^ 2 = s * ‖fG g χ‖ ^ 2 := fun χ hχ => by
          have hfz : fG z χ = ((1 - expI α) / 2) * fG g χ := by
            unfold fG; simp_rw [hlin, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, addChar_sum_ne_zero hχ, mul_zero, zero_add]; have : ∑ x : G, ((1 - expI α) / 2) * g x * star (χ x) = ((1 - expI α) / 2) * ∑ x : G, g x * star (χ x) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
            rw [this]; ring
          rw [hfz, norm_mul, mul_pow, hcoef_norm]
        have hV_sum : ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖fG g χ‖ ^ 2 = V := (by have h := Finset.add_sum_erase Finset.univ (fun χ => ‖fG g χ‖ ^ 2) (Finset.mem_univ (0 : AddChar G ℂ)); rw [hpg] at h; dsimp [V]; linarith); have hzp : ∑ χ : AddChar G ℂ, ‖fG z χ‖ ^ 2 = 1 := by
          rw [addChar_parseval]; have hz1 : ∀ x, ‖z x‖ = 1 := fun x => by rw [hz x]; split_ifs <;> [simp; exact expI_norm α]
          simp_rw [hz1, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'
        have hz0 : ‖fG z 0‖ ^ 2 = 1 - s * V := (by have h := Finset.add_sum_erase Finset.univ (fun χ => ‖fG z χ‖ ^ 2) (Finset.mem_univ (0 : AddChar G ℂ)); rw [hzp] at h; have hrest : ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), ‖fG z χ‖ ^ 2 = s * V := (by rw [Finset.sum_congr rfl fun χ hχ => hnz χ (Finset.mem_erase.mp hχ).1, ← Finset.mul_sum, hV_sum]); linarith); unfold entG; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar G ℂ)), hz0]
        rcases (sq_nonneg (Real.sin (α / 2))).eq_or_lt with hs0 | hs_pos
        · have hs_z : s = 0 := hs0.symm; rw [Finset.sum_eq_zero fun χ hχ => by rw [hnz χ (Finset.mem_erase.mp hχ).1, hs_z, zero_mul, negMulLog_zero], hs_z]; simp [negMulLog]
        · have hrest : ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), negMulLog (‖fG z χ‖ ^ 2) = s * (∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), negMulLog (‖fG g χ‖ ^ 2)) - s * V * log s := by
            have hpt : ∀ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), negMulLog (‖fG z χ‖ ^ 2) = s * negMulLog (‖fG g χ‖ ^ 2) - s * ‖fG g χ‖ ^ 2 * log s := fun χ hχ => (by rw [hnz χ (Finset.mem_erase.mp hχ).1, negMulLog_mul_pos hs_pos (sq_nonneg _)]); rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hV_sum]
          rw [hrest]; ring
      have h1 := hform θ y (fun x => by
        rcases hy x with h | h
        · simp [h]
        · by_cases h1 : y x = 1 <;> simp [h1, h])
      have h2 := hform (2 * θ) (y ^ 2) (fun x => by
        change (y x) ^ 2 = if y x = 1 then 1 else expI (2 * θ)
        rcases hy x with h | h
        · simp [h]
        · by_cases h1 : y x = 1
          · simp [h1]
          · rw [if_neg h1, h, expI_sq])
      dsimp only at h1 h2; rw [h1, h2]; set s := Real.sin (θ / 2) ^ 2; set V := 1 - ‖fG g 0‖ ^ 2; have hs0 : 0 ≤ s := sq_nonneg _; have hs1 : s ≤ 1 := (by dsimp [s]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]); have hV0 : 0 ≤ V := by dsimp [V]; have hle : ‖fG g 0‖ ^ 2 ≤ 1 := (by rw [← hpg]; exact Finset.single_le_sum (f := fun χ : AddChar G ℂ => ‖fG g χ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : AddChar G ℂ))); linarith
      have hV1 : V ≤ 1 := (by dsimp [V]; linarith [sq_nonneg ‖fG g 0‖]); have hs2_eq : Real.sin (2 * θ / 2) ^ 2 = 4 * s * (1 - s) := by
        rw [mul_div_cancel_left₀ _ (by norm_num)]; have hc : Real.cos (θ / 2) ^ 2 = 1 - s := by dsimp [s]; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := (by rw [← Real.sin_two_mul, mul_div_cancel₀ _ (by norm_num)]); rw [hsin2, mul_pow, mul_pow, hc]; dsimp [s]; ring
      have hspec_nn : 0 ≤ ∑ χ ∈ Finset.univ.erase (0 : AddChar G ℂ), negMulLog (‖fG g χ‖ ^ 2) := Finset.sum_nonneg fun χ _ => by
        have hle1 : ‖fG g χ‖ ^ 2 ≤ 1 := by rw [← hpg]; exact Finset.single_le_sum (f := fun χ' : AddChar G ℂ => ‖fG g χ'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ χ)
        rcases (sq_nonneg ‖fG g χ‖).eq_or_lt with h0 | hp
        · rw [← h0, negMulLog_zero]
        · unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le hle1))
      rw [hs2_eq]; have hhv := hV_sq_le_four hs0 hs1 hV0 hV1; have hcoef : 4 * s * (1 - s) ≤ 4 * s := (by nlinarith); nlinarith
    have hw_exp : w = expI w.arg := unit_eq_expI hw1
    rcases le_or_gt 0 w.arg with harg0 | harg_neg
    · exact hmain w.arg harg0 (Complex.arg_le_pi w) v (fun x => (hv_eq x).elim Or.inl fun h => Or.inr (h.trans hw_exp))
    · have hconj : ∀ x, star (v x) = 1 ∨ star (v x) = expI (-w.arg) := fun x =>
        (hv_eq x).elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr (by rw [h]; conv_lhs => rw [hw_exp]; exact (expI_neg w.arg).symm))
      have hsq_conj : (fun x => star ((v ^ 2) x)) = (fun x => star (v x)) ^ 2 := funext fun x => (by simp [Pi.pow_apply, star_pow]); rw [← entG_conj v, ← entG_conj (v ^ 2), hsq_conj]; exact hmain (-w.arg) (by linarith) (by linarith [Complex.neg_pi_lt_arg w]) (fun x => star (v x)) hconj
/-! #### Part 1B: Purely Analytic Unsorted `ZMod 4` Phase-Flow (`P69-2A(1)`) -/
private noncomputable def zmod4Char (k : Fin 4) : AddChar (ZMod 4) ℂ :=
  { toFun := fun x => Complex.I ^ (k.1 * x.val)
    map_zero_eq_one' := by simp
    map_add_eq_mul' := fun x y => by
      have hi4 : (Complex.I : ℂ) ^ 4 = 1 := by norm_num
      have hmod : ∀ m : ℕ, (Complex.I : ℂ) ^ m = Complex.I ^ (m % 4) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hi4, one_pow, one_mul]
      rw [← pow_add, ← mul_add, hmod (k.1 * (x.val + y.val)), hmod (k.1 * (x + y).val)]; congr 1
      have hxy : (x + y).val = (x.val + y.val) % 4 := ZMod.val_add x y
      rw [hxy, Nat.mul_mod_mod] }
private noncomputable def zmod4CharEquiv : Fin 4 ≃ AddChar (ZMod 4) ℂ :=
  { toFun := zmod4Char
    invFun := fun χ =>
      if χ 1 = 1 then 0 else if χ 1 = Complex.I then 1 else if χ 1 = -1 then 2 else 3
    left_inv := fun k => by
      have h1v : (1 : ZMod 4).val = 1 := by decide
      have hI1 : (Complex.I : ℂ) ≠ 1 := fun h => by have := congrArg Complex.im h; norm_num at this
      have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
      have hmI : (-1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
      have hnI1 : (-Complex.I : ℂ) ≠ 1 := fun h => by have := congrArg Complex.im h; norm_num at this
      have hnII : (-Complex.I : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
      have hnIm : (-Complex.I : ℂ) ≠ -1 := fun h => by have := congrArg Complex.im h; norm_num at this
      have hi3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      fin_cases k <;> simp [zmod4Char, h1v, Complex.I_sq, hi3, hI1, hm1, hmI, hnI1, hnII, hnIm]
    right_inv := fun χ => by
      have hw4 : χ 1 ^ 4 = 1 := by
        have h := χ.map_nsmul_eq_pow 4 (1 : ZMod 4)
        have h40 : (4 : ℕ) • (1 : ZMod 4) = 0 := by decide
        rw [h40, AddChar.map_zero_eq_one] at h; exact h.symm
      have hfac : (χ 1 - 1) * (χ 1 + 1) * (χ 1 - Complex.I) * (χ 1 + Complex.I) = 0 := by
        have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination hw4 - (χ 1 ^ 2 - 1) * hi2
      have hcases : χ 1 = 1 ∨ χ 1 = -1 ∨ χ 1 = Complex.I ∨ χ 1 = -Complex.I := by
        rcases mul_eq_zero.mp hfac with h123 | h4
        · rcases mul_eq_zero.mp h123 with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
        · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4)))
      have hpow : ∀ x : ZMod 4, χ x = χ 1 ^ x.val := fun x => by
        have h := χ.map_nsmul_eq_pow x.val (1 : ZMod 4); simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at h; exact h
      have hI1 : (Complex.I : ℂ) ≠ 1 := fun h => by have := congrArg Complex.im h; norm_num at this
      have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
      have hmI : (-1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
      ext x; rw [hpow x]; rcases hcases with h | h | h | h
      · simp [h, zmod4Char]
      · simp [h, hm1, hmI, zmod4Char]; rw [pow_mul, Complex.I_sq]
      · simp [h, hI1, zmod4Char]
      · have hne1 : (-Complex.I : ℂ) ≠ 1 := by intro heq; have := congrArg Complex.re heq; simp at this
        have hneI : (-Complex.I : ℂ) ≠ Complex.I := by intro heq; have := congrArg Complex.im heq; norm_num at this
        have hnem1 : (-Complex.I : ℂ) ≠ -1 := by intro heq; have := congrArg Complex.re heq; simp at this
        simp [h, hne1, hneI, hnem1, zmod4Char]; have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        rw [pow_mul, hi3] }
private lemma z4_quintic_bound {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ π / 2) : (π / 2 + u) * Real.sin u * log (Real.cos (u / 2) / Real.sin (u / 2)) ≤ 17 / 10 := by
  have hcos_pos : 0 < Real.cos (u / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩; have hsin_pos : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]); set x := Real.tan (u / 2); have hx_eq : x = Real.sin (u / 2) / Real.cos (u / 2) := Real.tan_eq_sin_div_cos (u / 2); have hx0 : 0 < x := (by rw [hx_eq]; exact div_pos hsin_pos hcos_pos); have hx1 : x ≤ 1 := by
    have hle : Real.tan (u / 2) ≤ Real.tan (π / 4) := Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith); simpa [Real.tan_pi_div_four] using hle
  set s := √x; have hs0 : 0 < s := sqrt_pos.mpr hx0; have hs1 : s ≤ 1 := sqrt_le_one.mpr hx1; have hs2 : s ^ 2 = x := sq_sqrt hx0.le; have hu_le : u ≤ 2 * s ^ 2 := by
    rw [hs2]; have htan : u / 2 ≤ Real.tan (u / 2) := by
      let F : ℝ → ℝ := fun t => Real.tan t - t; have hmono : MonotoneOn F (Set.Icc 0 (u / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (u / 2))
        ((Real.continuousOn_tan.mono fun t ht => (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hu1, Real.pi_pos]⟩).ne').sub continuousOn_id)
        (fun t ht => by rw [interior_Icc] at ht; exact ((Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hu1, Real.pi_pos]⟩).ne').fun_sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, hu1, Real.pi_pos]⟩; have hd : HasDerivAt F (1 / Real.cos t ^ 2 - 1) t := (Real.hasDerivAt_tan hc.ne').fun_sub (hasDerivAt_id' t); rw [hd.deriv]; have hc1 : Real.cos t ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
          rw [sub_nonneg, one_le_div (sq_pos_of_pos hc)]; exact hc1)
      have h := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith); simp only [F, Real.tan_zero, sub_zero] at h; linarith
    linarith
  have hsin_u : Real.sin u = 2 * s ^ 2 / (1 + s ^ 4) := by
    rw [show s ^ 4 = x ^ 2 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs2], hs2, hx_eq]; have h2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := (by rw [← Real.sin_two_mul, mul_div_cancel₀ _ (by norm_num)]); have hsq : Real.cos (u / 2) ^ 2 + Real.sin (u / 2) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have h1 : 1 + (Real.sin (u / 2) / Real.cos (u / 2)) ^ 2 = 1 / Real.cos (u / 2) ^ 2 := (by rw [div_pow, one_add_div (pow_ne_zero 2 hcos_pos.ne'), hsq]); rw [h2, h1]; field_simp [hcos_pos.ne']
  have hlog_le : log (Real.cos (u / 2) / Real.sin (u / 2)) ≤ (1 - s ^ 2) / s := by
    have hcot : Real.cos (u / 2) / Real.sin (u / 2) = (s ^ 2)⁻¹ := (by rw [hs2, hx_eq, inv_div]); rw [hcot, log_inv, log_pow]; push_cast; let F : ℝ → ℝ := fun t => (1 - t ^ 2) / t + 2 * log t; have hF1 : F 1 = 0 := (by simp [F]); have hanti : AntitoneOn F (Set.Icc s 1) := antitoneOn_of_deriv_nonpos (convex_Icc s 1)
      (((continuousOn_const.sub (continuousOn_pow 2)).div continuousOn_id fun t ht => (lt_of_lt_of_le hs0 ht.1).ne').add (continuousOn_const.mul (continuousOn_log.mono fun t ht => (lt_of_lt_of_le hs0 ht.1).ne')))
      (fun t ht => by rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans hs0 ht.1; exact ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).fun_div (hasDerivAt_id' t) ht0.ne').fun_add ((hasDerivAt_log ht0.ne').const_mul 2)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; have ht0 : 0 < t := lt_trans hs0 ht.1; have hd : HasDerivAt F (-(1 - t) ^ 2 / t ^ 2) t := ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).fun_div (hasDerivAt_id' t) ht0.ne').fun_add ((hasDerivAt_log ht0.ne').const_mul 2)).congr_deriv (by field_simp [ht0.ne']; ring)
        rw [hd.deriv]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _))
    have h := hanti ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1; rw [hF1] at h; dsimp [F] at h; linarith
  have hpi : π / 2 ≤ 8 / 5 := (by linarith [Real.pi_lt_d2]); have hlog_nn : 0 ≤ log (Real.cos (u / 2) / Real.sin (u / 2)) := log_nonneg ((one_le_div hsin_pos).mpr (by rw [← div_le_one hcos_pos]; exact hx_eq ▸ hx1)); have hmul : (π / 2 + u) * Real.sin u * log (Real.cos (u / 2) / Real.sin (u / 2)) ≤ (8 / 5 + 2 * s ^ 2) * (2 * s ^ 2 / (1 + s ^ 4)) * ((1 - s ^ 2) / s) := by
    have h1 : (π / 2 + u) * Real.sin u ≤ (8 / 5 + 2 * s ^ 2) * (2 * s ^ 2 / (1 + s ^ 4)) := (by rw [hsin_u]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)); exact mul_le_mul h1 hlog_le hlog_nn (by positivity)
  have hsimp : (8 / 5 + 2 * s ^ 2) * (2 * s ^ 2 / (1 + s ^ 4)) * ((1 - s ^ 2) / s) = 2 * s * (1 - s ^ 2) * (16 + 20 * s ^ 2) / (10 * (1 + s ^ 4)) := (by field_simp [hs0.ne', (by positivity : 0 < 1 + s ^ 4).ne']; ring); rw [hsimp] at hmul; refine hmul.trans ?_; rw [div_le_div_iff₀ (by positivity : 0 < 10 * (1 + s ^ 4)) (by norm_num : (0 : ℝ) < 10)]
  have hsos : 17 * (1 + s ^ 4) - 2 * s * (1 - s ^ 2) * (16 + 20 * s ^ 2) = (s - 3 / 5) ^ 2 * (40 * s ^ 3 + 65 * s ^ 2 + 278 / 5 * s + 1083 / 25) + (878 - 20 * s) / 625 := (by ring); have hpos_poly : 0 ≤ (s - 3 / 5) ^ 2 * (40 * s ^ 3 + 65 * s ^ 2 + 278 / 5 * s + 1083 / 25) + (878 - 20 * s) / 625 := (by have h1 : 0 ≤ 40 * s ^ 3 + 65 * s ^ 2 + 278 / 5 * s + 1083 / 25 := (by positivity); nlinarith [sq_nonneg (s - 3 / 5)]); linarith
private lemma thm_p0_flow (G : Type) [AddCommGroup G] [Fintype G] (φ : G → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : let N : ℝ := Fintype.card G
    N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, -((φ x - φ y) * Real.sin (φ x - φ y)) ≤ 2 * (N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Real.cos (φ x - φ y)) := by
  intro N; have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos; have h1sum : N⁻¹ ^ 2 * ∑ _x : G, ∑ _y : G, (1 : ℝ) = 1 := (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; change N⁻¹ ^ 2 * (N * N) = 1; rw [← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne')]); have hD : ∀ x y : G, 2 * Real.cos (φ x - φ y) + (φ x - φ y) * Real.sin (φ x - φ y) = 2 - 2 * Dfn |φ x - φ y| := fun x y => by
    have hev : Dfn |φ x - φ y| = Dfn (φ x - φ y) := by
      rcases le_or_gt 0 (φ x - φ y) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Dfn_even]
    rw [hev]; unfold Dfn; ring
  have hrew : 2 * (N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Real.cos (φ x - φ y)) - N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, -((φ x - φ y) * Real.sin (φ x - φ y)) = 2 - 2 * (N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Dfn |φ x - φ y|) := by
    have hsum : 2 * (∑ x : G, ∑ y : G, Real.cos (φ x - φ y)) - ∑ x : G, ∑ y : G, -((φ x - φ y) * Real.sin (φ x - φ y)) = 2 * (∑ _x : G, ∑ _y : G, (1 : ℝ)) - 2 * ∑ x : G, ∑ y : G, Dfn |φ x - φ y| := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by linarith [hD x y]
    have hmul := congrArg (fun z => N⁻¹ ^ 2 * z) hsum; rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc] at hmul; linarith
  suffices hD_le : N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Dfn |φ x - φ y| ≤ 1 by linarith
  let α : G → ℝ := fun x => φ x / π; have hα : ∀ x, 0 ≤ α x ∧ α x ≤ 1 := fun x => ⟨div_nonneg (hφ x).1 Real.pi_pos.le, (div_le_one Real.pi_pos).mpr (hφ x).2⟩; have hpt : ∀ x y : G, Dfn |φ x - φ y| ≤ 2 * (α x * (1 - α y) + (1 - α x) * α y) := fun x y => by
    have hab_le : |φ x - φ y| ≤ π := abs_le.mpr ⟨by linarith [(hφ x).1, (hφ y).2], by linarith [(hφ x).2, (hφ y).1]⟩; have h1 := Dfn_le_linear (abs_nonneg _) hab_le; have h2 : (2 / π) * |φ x - φ y| = 2 * |α x - α y| := by dsimp [α]; rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]; field_simp [Real.pi_pos.ne']
    have h3 : |α x - α y| ≤ α x * (1 - α y) + (1 - α x) * α y := abs_le.mpr ⟨by nlinarith [(hα x).1, (hα x).2, (hα y).1, (hα y).2], by nlinarith [(hα x).1, (hα x).2, (hα y).1, (hα y).2]⟩; linarith
  have hsum_le : ∑ x : G, ∑ y : G, Dfn |φ x - φ y| ≤ N ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y).trans ?_
    set S := ∑ x : G, α x; have hcompl : ∑ y : G, (1 - α y) = N - S := (by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]); have hinner : ∀ x : G, ∑ y : G, 2 * (α x * (1 - α y) + (1 - α x) * α y) = 2 * (α x * (N - S) + (1 - α x) * S) := fun x => by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcompl]
    have heval : ∑ x : G, ∑ y : G, 2 * (α x * (1 - α y) + (1 - α x) * α y) = 4 * S * (N - S) := (by simp_rw [hinner]; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hcompl]; ring); rw [heval]; nlinarith [sq_nonneg (2 * S - N)]
  have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ N⁻¹ ^ 2); rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne'), ← inv_pow] at hm; exact hm
private noncomputable def z4M (a b : ℝ) : ℝ := (Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2) / 2
private noncomputable def z4Y (a b : ℝ) : ℝ := (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) / 2
private noncomputable def z4dM (a b : ℝ) : ℝ := -(a / 2 * Real.cos (a / 2) * Real.sin (a / 2) + b / 2 * Real.cos (b / 2) * Real.sin (b / 2))
private noncomputable def z4p0 (a b c : ℝ) : ℝ := (Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2 + 2 * Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 4
private noncomputable def z4p2 (a b c : ℝ) : ℝ := (Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2 - 2 * Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 4
private noncomputable def z4p1 (a b c : ℝ) : ℝ := (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2 + 2 * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin c) / 4
private noncomputable def z4p3 (a b c : ℝ) : ℝ := (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2 - 2 * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin c) / 4
private noncomputable def z4d0 (a b c : ℝ) : ℝ := -(a / 2 * Real.cos (a / 2) * Real.sin (a / 2) + b / 2 * Real.cos (b / 2) * Real.sin (b / 2) +
    a / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.cos c + b / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.cos c + c * Real.cos (a / 2) * Real.cos (b / 2) * Real.sin c) / 2
private noncomputable def z4d2 (a b c : ℝ) : ℝ := -(a / 2 * Real.cos (a / 2) * Real.sin (a / 2) + b / 2 * Real.cos (b / 2) * Real.sin (b / 2) -
    a / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.cos c - b / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.cos c - c * Real.cos (a / 2) * Real.cos (b / 2) * Real.sin c) / 2
private noncomputable def z4d1 (a b c : ℝ) : ℝ := (a / 2 * Real.sin (a / 2) * Real.cos (a / 2) + b / 2 * Real.sin (b / 2) * Real.cos (b / 2) +
    a / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin c + b / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin c + c * Real.sin (a / 2) * Real.sin (b / 2) * Real.cos c) / 2
private noncomputable def z4d3 (a b c : ℝ) : ℝ := (a / 2 * Real.sin (a / 2) * Real.cos (a / 2) + b / 2 * Real.sin (b / 2) * Real.cos (b / 2) -
    a / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin c - b / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin c - c * Real.sin (a / 2) * Real.sin (b / 2) * Real.cos c) / 2
private lemma z4_haY_nn {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha_pi : a ≤ π) (hb_pi : b ≤ π) : 0 ≤ 2 * z4Y a b + z4dM a b := by
  have hD_ab : 2 * z4Y a b + z4dM a b = (Dfn a + Dfn b) / 2 := by
    unfold Dfn z4Y z4dM; have hca2 := Real.cos_two_mul (a / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hca2; have hcb2 := Real.cos_two_mul (b / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hcb2; have hsa2 := Real.sin_two_mul (a / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hsa2; have hsb2 := Real.sin_two_mul (b / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hsb2
    linear_combination (1 / 2) * (hca2 + 2 * Real.sin_sq_add_cos_sq (a / 2)) + (a / 4) * hsa2 + (1 / 2) * (hcb2 + 2 * Real.sin_sq_add_cos_sq (b / 2)) + (b / 4) * hsb2
  rw [hD_ab]; linarith only [Dfn_nonneg ha0 ha_pi, Dfn_nonneg hb0 hb_pi]
private lemma zmod4_case1_DT1_nn {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha_pi : a ≤ π) (hb_pi : b ≤ π) (hc_half : c ≤ π / 2) : 0 ≤ if z4p1 a b c = 0 ∨ z4p3 a b c = 0 then 0 else (2 * z4p1 a b c - z4d1 a b c) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4Y a b / z4p3 a b c) := by
  split_ifs with h13
  · exact le_rfl
  · push Not at h13
    have hsa : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have hsb : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have hsc : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi hc0 (by linarith [Real.pi_pos]); have hcc : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hc_half⟩
    have hp1p : 0 < z4p1 a b c := lt_of_le_of_ne (by unfold z4p1; nlinarith [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), hsc, mul_nonneg hsa hsb]) (Ne.symm h13.1); have hp3p : 0 < z4p3 a b c := lt_of_le_of_ne (by unfold z4p3; nlinarith [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), Real.sin_le_one c, mul_nonneg hsa hsb]) (Ne.symm h13.2); have hp13 : z4p1 a b c + z4p3 a b c = z4Y a b := by unfold z4p1 z4p3 z4Y; ring
    have hd13 : z4d1 a b c + z4d3 a b c = -z4dM a b := (by unfold z4d1 z4d3 z4dM; ring); have hYp : 0 < z4Y a b := (by linarith only [hp1p, hp3p, hp13]); have haY_nn : 0 ≤ 2 * z4Y a b + z4dM a b := z4_haY_nn ha0 hb0 ha_pi hb_pi; have hp1_ge : z4p3 a b c ≤ z4p1 a b c := (by unfold z4p1 z4p3; nlinarith only [mul_nonneg (mul_nonneg hsa hsb) hsc]); have hlog_ge : 0 ≤ log (z4p1 a b c / z4p3 a b c) := log_nonneg ((one_le_div hp3p).mpr hp1_ge)
    have hlog_Y1 : 0 ≤ log (z4Y a b / z4p1 a b c) := log_nonneg ((one_le_div hp1p).mpr (by linarith only [hp3p, hp13])); have hq1_eq : (2 * z4p1 a b c - z4d1 a b c) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4Y a b / z4p3 a b c) = (2 * z4Y a b + z4dM a b) * (z4p1 a b c / z4Y a b * log (z4Y a b / z4p1 a b c) + z4p3 a b c / z4Y a b * log (z4Y a b / z4p3 a b c)) +
        ((z4d1 a b c * z4Y a b + z4p1 a b c * z4dM a b) / z4Y a b) * log (z4p1 a b c / z4p3 a b c) := by
      have hdM_eq : z4dM a b = -(z4d1 a b c + z4d3 a b c) := (by linarith only [hd13]); rw [log_div hYp.ne' hp1p.ne', log_div hYp.ne' hp3p.ne', log_div hp1p.ne' hp3p.ne']; field_simp [hYp.ne']; rw [← hp13, hdM_eq]; ring
    rw [hq1_eq]; refine add_nonneg (mul_nonneg haY_nn (add_nonneg (mul_nonneg (div_nonneg hp1p.le hYp.le) hlog_Y1) (mul_nonneg (div_nonneg hp3p.le hYp.le) (log_nonneg ((one_le_div hp3p).mpr (by linarith only [hp1p, hp13])))))) ?_; refine mul_nonneg (div_nonneg ?_ hYp.le) hlog_ge
    have hnum : 8 * (z4d1 a b c * z4Y a b + z4p1 a b c * z4dM a b) = 2 * (Real.sin (a / 2) ^ 2 - Real.sin (b / 2) ^ 2) * (b / 2 * Real.sin (a / 2) * Real.cos (b / 2) - a / 2 * Real.cos (a / 2) * Real.sin (b / 2)) * Real.sin c + 2 * c * Real.cos c * Real.sin (a / 2) * Real.sin (b / 2) * (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) := by unfold z4d1 z4Y z4p1 z4dM; ring
    have hpair_nn : 0 ≤ (Real.sin (a / 2) ^ 2 - Real.sin (b / 2) ^ 2) * (b / 2 * Real.sin (a / 2) * Real.cos (b / 2) - a / 2 * Real.cos (a / 2) * Real.sin (b / 2)) := by
      rcases le_total (a / 2) (b / 2) with hab | hba
      · have hs_le : Real.sin (a / 2) ≤ Real.sin (b / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hab; have h1 : Real.sin (a / 2) ^ 2 ≤ Real.sin (b / 2) ^ 2 := (by nlinarith only [hsa, hsb, hs_le]); have h2 := sin_cot_antitone_pair (by linarith) hab (by linarith); exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h1]) (by linarith only [h2])
      · have hs_le : Real.sin (b / 2) ≤ Real.sin (a / 2) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hba; have h1 : Real.sin (b / 2) ^ 2 ≤ Real.sin (a / 2) ^ 2 := (by nlinarith only [hsa, hsb, hs_le]); have h2 := sin_cot_antitone_pair (by linarith) hba (by linarith); exact mul_nonneg (by linarith only [h1]) (by linarith only [h2])
    have hterm2 : 0 ≤ 2 * c * Real.cos c * Real.sin (a / 2) * Real.sin (b / 2) * (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) := (by positivity); linarith only [hnum, mul_nonneg hpair_nn hsc, hterm2]
private lemma zmod4_case1_DT0_nn {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha_pi : a ≤ π) (hb_pi : b ≤ π) (hc_half : c ≤ π / 2) (hDbit_ge : 0 ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) (hDbit_lb_M : 2 * z4M a b * (-log (z4M a b)) ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) : 0 ≤ ((2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) + (if z4p0 a b c = 0 ∨ z4p2 a b c = 0 then 0 else (2 * z4p0 a b c - z4d0 a b c) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4M a b / z4p2 a b c)) := by
  split_ifs with h02
  · linarith only [hDbit_ge]
  · push Not at h02
    have hca : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩; have hcb : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩; have hsa : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have hsb : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hcc : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hc_half⟩; have hMY : z4M a b + z4Y a b = 1 := (by unfold z4M z4Y; linarith [Real.sin_sq_add_cos_sq (a / 2), Real.sin_sq_add_cos_sq (b / 2)]); have hY0 : 0 ≤ z4Y a b := (by unfold z4Y; positivity); have hp02 : z4p0 a b c + z4p2 a b c = z4M a b := (by unfold z4p0 z4p2 z4M; ring); have hd02 : z4d0 a b c + z4d2 a b c = z4dM a b := by unfold z4d0 z4d2 z4dM; ring
    have hp0p : 0 < z4p0 a b c := lt_of_le_of_ne (by unfold z4p0; nlinarith [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), Real.neg_one_le_cos c, mul_nonneg hca hcb]) (Ne.symm h02.1); have hp2p : 0 < z4p2 a b c := lt_of_le_of_ne (by unfold z4p2; nlinarith [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), Real.cos_le_one c, mul_nonneg hca hcb]) (Ne.symm h02.2); have hMp : 0 < z4M a b := (by linarith only [hp0p, hp2p, hp02]); have haM_nn : 0 ≤ 2 * z4M a b - z4dM a b := by
      have hpos : 0 ≤ a / 2 * Real.cos (a / 2) * Real.sin (a / 2) + b / 2 * Real.cos (b / 2) * Real.sin (b / 2) := (by positivity); have hdM : z4dM a b ≤ 0 := (by unfold z4dM; linarith only [hpos]); linarith only [hMp, hdM]
    have hp0_ge : z4p2 a b c ≤ z4p0 a b c := by unfold z4p0 z4p2; nlinarith only [mul_nonneg (mul_nonneg hca hcb) hcc]
    have hrew0 : (2 * z4p0 a b c - z4d0 a b c) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4M a b / z4p2 a b c) = (2 * z4M a b - z4dM a b) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4p0 a b c / z4p2 a b c) := by rw [log_div hMp.ne' hp0p.ne', log_div hMp.ne' hp2p.ne', log_div hp0p.ne' hp2p.ne', ← hp02, ← hd02]; ring
    rw [hrew0]; have hlog_M0 : 0 ≤ log (z4M a b / z4p0 a b c) := log_nonneg ((one_le_div hp0p).mpr (by linarith only [hp2p, hp02])); have hlog_02 : 0 ≤ log (z4p0 a b c / z4p2 a b c) := log_nonneg ((one_le_div hp2p).mpr hp0_ge); by_cases ha2 : 0 ≤ 2 * z4p2 a b c - z4d2 a b c
    · linarith only [hDbit_ge, mul_nonneg haM_nn hlog_M0, mul_nonneg ha2 hlog_02]
    · push Not at ha2
      set A2 := (Real.cos (a / 2) - Real.cos (b / 2)) ^ 2; have h4p2 : 4 * z4p2 a b c = A2 + 4 * Real.cos (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 := by unfold z4p2; dsimp [A2]; have hc2 := Real.cos_two_mul (c / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hc2; linear_combination -2 * Real.cos (a / 2) * Real.cos (b / 2) * (hc2 + 2 * Real.sin_sq_add_cos_sq (c / 2))
      have hA2_deriv : 2 * (Real.cos (a / 2) - Real.cos (b / 2)) * (-a / 2 * Real.sin (a / 2) + b / 2 * Real.sin (b / 2)) ≤ 4 * A2 := by
        set x := (a + b) / 4; set y := (a - b) / 4; have hxy1 : x + y = a / 2 := (by dsimp [x, y]; ring); have hxy2 : x - y = b / 2 := (by dsimp [x, y]; ring); have hdiff : Real.cos (a / 2) - Real.cos (b / 2) = -2 * Real.sin x * Real.sin y := by have h1 := Real.cos_add x y; have h2 := Real.cos_sub x y; rw [hxy1] at h1; rw [hxy2] at h2; linarith only [h1, h2]
        have hderiv : -a / 2 * Real.sin (a / 2) + b / 2 * Real.sin (b / 2) = -2 * (x * Real.cos x * Real.sin y + y * Real.sin x * Real.cos y) := (by have h1 := Real.sin_add x y; have h2 := Real.sin_sub x y; rw [hxy1] at h1; rw [hxy2] at h2; dsimp [x, y] at h1 h2 ⊢; linear_combination -(a / 2) * h1 + (b / 2) * h2); rw [hdiff, hderiv]; dsimp [A2]; rw [hdiff]; have h1 := sin_mul_cos_le_sq (w := x) (abs_le.mpr ⟨by dsimp [x]; linarith [Real.pi_pos], by dsimp [x]; linarith⟩)
        have h2 := sin_mul_cos_le_sq (w := y) (abs_le.mpr ⟨by dsimp [y]; linarith [Real.pi_pos], by dsimp [y]; linarith [Real.pi_pos]⟩); nlinarith only [h1, h2, sq_nonneg (Real.sin x), sq_nonneg (Real.sin y)]
      have hB2_deriv : 4 * (-(a / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 + b / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2) + Real.cos (a / 2) * Real.cos (b / 2) * (c * Real.sin (c / 2) * Real.cos (c / 2))) ≤ 2 * (4 * Real.cos (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2) := by
        have h1 : 0 ≤ a / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 := (by positivity); have h2 : 0 ≤ b / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2 := (by positivity); have h3 : c / 2 * Real.sin (c / 2) * Real.cos (c / 2) ≤ Real.sin (c / 2) ^ 2 := sin_mul_cos_le_sq (w := c / 2) (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩); nlinarith only [h1, h2, h3, mul_nonneg hca hcb]
      have hs_le : z4d2 a b c - 2 * z4p2 a b c ≤ A2 / 2 := by
        have h4d2 : 4 * z4d2 a b c = 2 * (Real.cos (a / 2) - Real.cos (b / 2)) * (-a / 2 * Real.sin (a / 2) + b / 2 * Real.sin (b / 2)) + 4 * (-(a / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 + b / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2) + Real.cos (a / 2) * Real.cos (b / 2) * (c * Real.sin (c / 2) * Real.cos (c / 2))) := by
          unfold z4d2; have hc2 := Real.cos_two_mul (c / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hc2; have hs2 := Real.sin_two_mul (c / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hs2; linear_combination 2 * (a / 2 * Real.sin (a / 2) * Real.cos (b / 2) + b / 2 * Real.cos (a / 2) * Real.sin (b / 2)) * (hc2 + 2 * Real.sin_sq_add_cos_sq (c / 2)) + 2 * c * Real.cos (a / 2) * Real.cos (b / 2) * hs2
        linarith only [h4p2, hA2_deriv, hB2_deriv, h4d2]
      have hA2_pos : 0 < A2 := (by linarith only [ha2, hs_le]); set u := A2 / (4 * z4M a b); have hu_pos : 0 < u := div_pos hA2_pos (by positivity); have hp2_ge : A2 / 4 ≤ z4p2 a b c := by linarith only [h4p2, show 0 ≤ 4 * Real.cos (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 by positivity]
      have hlog_bound : log (z4p0 a b c / z4p2 a b c) ≤ log (1 / u) := (by refine log_le_log (div_pos hp0p hp2p) ?_; dsimp [u]; rw [one_div_div, div_le_div_iff₀ hp2p hA2_pos]; nlinarith only [hp02, hp0p, hp2p, hp2_ge, hA2_pos]); have hterm_lb : (2 * z4p2 a b c - z4d2 a b c) * log (z4p0 a b c / z4p2 a b c) ≥ -2 * z4M a b * negMulLog u := by
        have h1 : (z4d2 a b c - 2 * z4p2 a b c) * log (z4p0 a b c / z4p2 a b c) ≤ (A2 / 2) * log (1 / u) := mul_le_mul hs_le hlog_bound hlog_02 (by positivity); have h2 : (A2 / 2) * log (1 / u) = 2 * z4M a b * negMulLog u := (by dsimp [u]; unfold negMulLog; rw [one_div, log_inv]; field_simp [hMp.ne']; ring); linarith only [h1, h2]
      suffices hcmp : negMulLog u ≤ -log (z4M a b) by nlinarith only [hDbit_lb_M, hterm_lb, hcmp, hMp, mul_nonneg haM_nn hlog_M0]
      by_cases hY3 : 1 / 3 ≤ z4Y a b
      · have hM_le : z4M a b ≤ 2 / 3 := by linarith only [hMY, hY3]
        have hlog_ge : log (3 / 2) ≤ -log (z4M a b) := (by have := log_le_log hMp hM_le; rw [show log (2 / 3) = -log (3 / 2) by rw [← log_inv, inv_div]] at this; linarith only [this]); have hinv_e : exp (-1) ≤ log (3 / 2) := by
          have he_lt : exp 1 < 272 / 100 := (by linarith [Real.exp_one_lt_d9]); have he_gt : 271 / 100 < exp 1 := (by linarith [Real.exp_one_gt_d9]); have hexp_lt : exp (exp (-1)) < 3 / 2 := by
            have h1 : exp (-1) < 2 / 5 := (by rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]; linarith only [he_gt]); have h2 : exp (exp (-1)) < exp (2 / 5) := exp_lt_exp.mpr h1; have h3 : exp (2 / 5) ^ 5 < (3 / 2 : ℝ) ^ 5 := by rw [← exp_nat_mul]; norm_num; rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, exp_nat_mul]; nlinarith only [exp_pos 1, he_lt]
            have h4 : exp (2 / 5) < 3 / 2 := (by by_contra h; push Not at h; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h 5; linarith only [h3, this]); linarith only [h2, h4]
          have := log_le_log (exp_pos _) hexp_lt.le; rwa [log_exp] at this
        linarith only [hlog_ge, hinv_e, negMulLog_le_inv_e hu_pos.le]
      · push Not at hY3
        have hu_le_w : u ≤ z4Y a b ^ 2 / (2 * z4M a b ^ 2) := by
          have hsum_sq : (Real.cos (a / 2) + Real.cos (b / 2)) ^ 2 ≥ 2 * z4M a b := (by unfold z4M; nlinarith only [mul_nonneg hca hcb]); have hprod : A2 * (Real.cos (a / 2) + Real.cos (b / 2)) ^ 2 ≤ 4 * z4Y a b ^ 2 := by
            have h1 : (Real.cos (a / 2) - Real.cos (b / 2)) * (Real.cos (a / 2) + Real.cos (b / 2)) = Real.sin (b / 2) ^ 2 - Real.sin (a / 2) ^ 2 := (by linarith [Real.sin_sq_add_cos_sq (a / 2), Real.sin_sq_add_cos_sq (b / 2)]); have h2 : A2 * (Real.cos (a / 2) + Real.cos (b / 2)) ^ 2 = (Real.sin (b / 2) ^ 2 - Real.sin (a / 2) ^ 2) ^ 2 := (by dsimp [A2]; rw [← mul_pow, h1]); rw [h2]; unfold z4Y; nlinarith only [sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2))]
          dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; have h1 : A2 * (2 * z4M a b) ≤ 4 * z4Y a b ^ 2 := (by nlinarith only [hsum_sq, hprod, hA2_pos]); nlinarith only [h1, hMp]
        set w := z4Y a b ^ 2 / (2 * z4M a b ^ 2); have hY_pos : 0 < z4Y a b := (by by_contra h; push Not at h; have hY0' : z4Y a b = 0 := le_antisymm h hY0; dsimp [w] at hu_le_w; rw [hY0'] at hu_le_w; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hu_le_w; linarith only [hu_pos, hu_le_w]); have hw_pos : 0 < w := div_pos (sq_pos_of_pos hY_pos) (by positivity); have hw_le : w ≤ exp (-1) := by
          have hM_gt : 2 / 3 < z4M a b := (by linarith only [hMY, hY3]); have hw_lt : w < 1 / 8 := (by dsimp [w]; rw [div_lt_iff₀ (by positivity)]; nlinarith only [hY_pos, hY3, hM_gt]); have he_lt : exp 1 < 3 := (by linarith [Real.exp_one_lt_d9]); have : 1 / 3 < exp (-1) := (by rw [exp_neg, one_div, inv_lt_inv₀ (by norm_num) (exp_pos 1)]; exact he_lt); linarith only [hw_lt, this]
        have hmono_nml : MonotoneOn negMulLog (Set.Icc 0 (exp (-1))) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (exp (-1))) continuous_negMulLog.continuousOn
          (fun t ht => by rw [interior_Icc] at ht; have hfn : negMulLog = fun x => -(x * log x) := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.1.ne')).neg.differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht; have hd : HasDerivAt negMulLog (-(log t + 1)) t := by have hfn : negMulLog = fun x => -(x * log x) := funext fun _ => (by unfold negMulLog; ring); rw [hfn]; exact ((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.1.ne')).neg.congr_deriv (by rw [mul_inv_cancel₀ ht.1.ne']; ring)
            rw [hd.deriv]; have hl := log_le_log ht.1 ht.2.le; rw [log_exp] at hl; linarith only [hl])
        have hnml_u_le_w : negMulLog u ≤ negMulLog w := hmono_nml ⟨hu_pos.le, hu_le_w.trans hw_le⟩ ⟨hw_pos.le, hw_le⟩ hu_le_w; have hnml_w_le : negMulLog w ≤ (2 / exp 1) * √w := by
          have hsqw : 0 < √w := sqrt_pos.mpr hw_pos; have hl := log_le_div_e (one_div_pos.mpr hsqw); rw [one_div, log_inv] at hl; have hlw : -log w = 2 * (-log (√w)) := (by rw [log_sqrt hw_pos.le]; ring); unfold negMulLog; have hm := mul_le_mul_of_nonneg_left hl hw_pos.le; have hsimp : w * ((√w)⁻¹ / exp 1) = √w / exp 1 := by have h1 : w * (√w)⁻¹ = √w := (by rw [mul_inv_eq_iff_eq_mul₀ hsqw.ne', mul_self_sqrt hw_pos.le]); rw [mul_div_assoc', h1]
          linarith only [hm, hsimp, show -w * log w = 2 * (w * (-log (√w))) by linear_combination w * hlw, show (2 / exp 1) * √w = 2 * (√w / exp 1) by ring]
        have hsqrt_w : √w = z4Y a b / (√2 * z4M a b) := (by dsimp [w]; rw [sqrt_div (sq_nonneg _), sqrt_sq hY_pos.le, sqrt_mul (by norm_num), sqrt_sq hMp.le]); have h2e_lt : (2 / exp 1) * (z4Y a b / (√2 * z4M a b)) ≤ z4Y a b := by
          have hM_gt : 2 / 3 < z4M a b := (by linarith only [hMY, hY3]); have he_gt : 27 / 10 < exp 1 := (by linarith [Real.exp_one_gt_d9]); have hcoef : 2 / exp 1 / (√2 * z4M a b) ≤ 1 := by
            rw [div_le_one (by positivity), div_le_iff₀ (exp_pos 1)]; have hme : 9 / 5 ≤ z4M a b * exp 1 := (by nlinarith only [hM_gt, he_gt]); have hsq : (2 : ℝ) ^ 2 ≤ (√2 * z4M a b * exp 1) ^ 2 := (by rw [mul_pow, mul_pow, sq_sqrt (by norm_num)]; nlinarith only [hme]); nlinarith only [hsq, mul_nonneg (mul_nonneg (sqrt_nonneg 2) hMp.le) (exp_pos 1).le]
          have hrew' : (2 / exp 1) * (z4Y a b / (√2 * z4M a b)) = (2 / exp 1 / (√2 * z4M a b)) * z4Y a b := (by ring); rw [hrew']; nlinarith only [hcoef, hY_pos]
        have hY_le_log : z4Y a b ≤ -log (z4M a b) := (by linarith only [log_le_sub_one_of_pos hMp, hMY]); rw [hsqrt_w] at hnml_w_le; linarith only [hnml_u_le_w, hnml_w_le, h2e_lt, hY_le_log]
private lemma z4_A3_deriv {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha_pi : a ≤ π) (hb_pi : b ≤ π) : 2 * (Real.sin (a / 2) - Real.sin (b / 2)) * (a / 2 * Real.cos (a / 2) - b / 2 * Real.cos (b / 2)) ≤ 2 * (Real.sin (a / 2) - Real.sin (b / 2)) ^ 2 := by
  set x := (a + b) / 4; set y := (a - b) / 4; have hxy1 : x + y = a / 2 := (by dsimp [x, y]; ring); have hxy2 : x - y = b / 2 := (by dsimp [x, y]; ring); have hdiff : Real.sin (a / 2) - Real.sin (b / 2) = 2 * Real.cos x * Real.sin y := by have h1 := Real.sin_add x y; have h2 := Real.sin_sub x y; rw [hxy1] at h1; rw [hxy2] at h2; linarith only [h1, h2]
  have hderiv : a / 2 * Real.cos (a / 2) - b / 2 * Real.cos (b / 2) = 2 * (y * Real.cos x * Real.cos y - x * Real.sin x * Real.sin y) := (by have h1 := Real.cos_add x y; have h2 := Real.cos_sub x y; rw [hxy1] at h1; rw [hxy2] at h2; dsimp [x, y] at h1 h2 ⊢; linear_combination (a / 2) * h1 - (b / 2) * h2); rw [hdiff, hderiv]; have hx0 : 0 ≤ x := (by dsimp [x]; linarith only [ha0, hb0]); have hx_half : x ≤ π / 2 := by dsimp [x]; linarith only [ha_pi, hb_pi]
  have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx_half⟩; have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos]); have h1 := sin_mul_cos_le_sq (w := y) (abs_le.mpr ⟨by dsimp [y]; linarith [Real.pi_pos], by dsimp [y]; linarith [Real.pi_pos]⟩); have h2 : 0 ≤ x * Real.cos x * Real.sin x * Real.sin y ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg hx0 hcx) hsx) (sq_nonneg _)
  nlinarith only [h1, h2, sq_nonneg (Real.cos x)]
private lemma z4_case2_ratio {a b c u P : ℝ} (hu0 : 0 < u) (hu1 : u ≤ π / 2) (hp3p : 0 < z4p3 a b c) (hP : P = Real.sin (a / 2) * Real.sin (b / 2)) (hP_le_Y : P ≤ z4Y a b) (hsin_c : Real.sin c = Real.cos u) : z4p1 a b c / z4p3 a b c ≤ (Real.cos (u / 2) / Real.sin (u / 2)) ^ 2 := by
  have hsin_p : 0 < Real.sin (u / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith only [hu0]) (by linarith [Real.pi_pos, hu1]); have hc := Real.cos_two_mul (u / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hc; have h1m : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := (by linear_combination -hc - 2 * Real.sin_sq_add_cos_sq (u / 2)); have h1p : 1 + Real.cos u = 2 * Real.cos (u / 2) ^ 2 := (by linear_combination hc); rw [div_pow, div_le_div_iff₀ hp3p (sq_pos_of_pos hsin_p)]
  have hp1_eq : 2 * z4p1 a b c = z4Y a b + P * Real.cos u := (by unfold z4p1 z4Y; rw [hP, hsin_c]; ring); have hp3_eq : 2 * z4p3 a b c = z4Y a b - P * Real.cos u := (by unfold z4p3 z4Y; rw [hP, hsin_c]; ring); have hcu : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hu0], hu1⟩
  have h4 : 4 * (z4p1 a b c * Real.sin (u / 2) ^ 2 - z4p3 a b c * Real.cos (u / 2) ^ 2) = -2 * (z4Y a b - P) * Real.cos u := (by linear_combination (1 - Real.cos u) * hp1_eq - (1 + Real.cos u) * hp3_eq - (2 * z4p1 a b c) * h1m + (2 * z4p3 a b c) * h1p); linarith only [h4, mul_nonneg (sub_nonneg.mpr hP_le_Y) hcu]
private lemma z4_case2_neg_branch {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha_pi : a ≤ π) (hb_pi : b ≤ π) (hc_gt : π / 2 < c) (hc_pi : c ≤ π) (hp1p : 0 < z4p1 a b c) (hp3p : 0 < z4p3 a b c) (hY0 : 0 ≤ z4Y a b) (haY_nn : 0 ≤ 2 * z4Y a b + z4dM a b) (hDbit_lb : 2 * z4Y a b ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) (hlog_Y1 : 0 ≤ log (z4Y a b / z4p1 a b c)) (hlog_13 : 0 ≤ log (z4p1 a b c / z4p3 a b c)) : 0 ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b)) + ((2 * z4Y a b + z4dM a b) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4p1 a b c / z4p3 a b c)) := by
  have hsa : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ha0]) (by linarith only [ha_pi, Real.pi_pos]); have hsb : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hb0]) (by linarith only [hb_pi, Real.pi_pos]); set u := c - π / 2; have hu0 : 0 < u := (by dsimp [u]; linarith only [hc_gt]); have hu1 : u ≤ π / 2 := by dsimp [u]; linarith only [hc_pi]
  have hcos_c : Real.cos c = -Real.sin u := (by rw [show c = u + π / 2 by dsimp [u]; ring, Real.cos_add_pi_div_two]); have hsin_c : Real.sin c = Real.cos u := (by rw [show c = u + π / 2 by dsimp [u]; ring, Real.sin_add_pi_div_two]); set A3 := (Real.sin (a / 2) - Real.sin (b / 2)) ^ 2; set P := Real.sin (a / 2) * Real.sin (b / 2); have hP_nn : 0 ≤ P := mul_nonneg hsa hsb
  have hP_le_Y : P ≤ z4Y a b := (by unfold z4Y; dsimp [P]; nlinarith only [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2))]); have h4p3 : 4 * z4p3 a b c = A3 + 2 * P * (1 - Real.sin c) := (by unfold z4p3; dsimp [A3, P]; ring); have hA3_deriv : 2 * (Real.sin (a / 2) - Real.sin (b / 2)) * (a / 2 * Real.cos (a / 2) - b / 2 * Real.cos (b / 2)) ≤ 2 * A3 := z4_A3_deriv ha0 hb0 ha_pi hb_pi
  have hB3_deriv : 2 * (a / 2 * Real.cos (a / 2) * Real.sin (b / 2) + b / 2 * Real.sin (a / 2) * Real.cos (b / 2)) * (1 - Real.sin c) + 2 * P * (c * Real.sin u) ≤ 2 * (2 * P * (1 - Real.sin c)) + 2 * P * (c * Real.sin u) := by
    have h1 : a / 2 * Real.cos (a / 2) ≤ Real.sin (a / 2) := mul_cos_le_sin (by linarith only [ha0]) (by linarith only [ha_pi]); have h2 : b / 2 * Real.cos (b / 2) ≤ Real.sin (b / 2) := mul_cos_le_sin (by linarith only [hb0]) (by linarith only [hb_pi]); have h1m : 0 ≤ 1 - Real.sin c := (by linarith only [Real.sin_le_one c]); dsimp [P]; nlinarith only [h1m, mul_le_mul_of_nonneg_right h1 hsb, mul_le_mul_of_nonneg_left h2 hsa]
  have ha3_bound : z4d3 a b c - 2 * z4p3 a b c ≤ (1 / 2) * P * (c * Real.sin u) := by
    have h4d3 : 4 * z4d3 a b c = 2 * (Real.sin (a / 2) - Real.sin (b / 2)) * (a / 2 * Real.cos (a / 2) - b / 2 * Real.cos (b / 2)) + 2 * (a / 2 * Real.cos (a / 2) * Real.sin (b / 2) + b / 2 * Real.sin (a / 2) * Real.cos (b / 2)) * (1 - Real.sin c) + 2 * P * (c * Real.sin u) := (by unfold z4d3; dsimp [P]; rw [hcos_c]; ring); linarith only [h4p3, hA3_deriv, hB3_deriv, h4d3, sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2))]
  have hratio_le : z4p1 a b c / z4p3 a b c ≤ (Real.cos (u / 2) / Real.sin (u / 2)) ^ 2 := z4_case2_ratio hu0 hu1 hp3p rfl hP_le_Y hsin_c; have hlog_le : log (z4p1 a b c / z4p3 a b c) ≤ 2 * log (Real.cos (u / 2) / Real.sin (u / 2)) := (by have hl := log_le_log (div_pos hp1p hp3p) hratio_le; rw [log_pow] at hl; push_cast at hl; exact hl); have hq5 := z4_quintic_bound hu0 hu1; rw [show π / 2 + u = c by dsimp [u]; ring] at hq5
  have hprod : (z4d3 a b c - 2 * z4p3 a b c) * log (z4p1 a b c / z4p3 a b c) ≤ P * (c * Real.sin u * log (Real.cos (u / 2) / Real.sin (u / 2))) := by
    have hsu_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (by linarith only [hu1, Real.pi_pos]); have hc_nn : 0 ≤ c := (by linarith only [hc_gt, Real.pi_pos]); have hpos_rhs : 0 ≤ (1 / 2) * P * (c * Real.sin u) := mul_nonneg (mul_nonneg (by norm_num) hP_nn) (mul_nonneg hc_nn hsu_nn); have h1 := mul_le_mul ha3_bound hlog_le hlog_13 hpos_rhs
    have h2 : (1 / 2) * P * (c * Real.sin u) * (2 * log (Real.cos (u / 2) / Real.sin (u / 2))) = P * (c * Real.sin u * log (Real.cos (u / 2) / Real.sin (u / 2))) := (by ring); linarith only [h1, h2]
  have hP_q5 : P * (c * Real.sin u * log (Real.cos (u / 2) / Real.sin (u / 2))) ≤ (17 / 10) * z4Y a b := by have h1 : P * (c * Real.sin u * log (Real.cos (u / 2) / Real.sin (u / 2))) ≤ P * (17 / 10) := mul_le_mul_of_nonneg_left hq5 hP_nn; linarith only [h1, hP_le_Y]
  have hneg : -(z4d3 a b c - 2 * z4p3 a b c) = 2 * z4p3 a b c - z4d3 a b c := (by ring); have hm_nn : 0 ≤ (2 * z4Y a b + z4dM a b) * log (z4Y a b / z4p1 a b c) := mul_nonneg haY_nn hlog_Y1; linarith only [hDbit_lb, hprod, hP_q5, hY0, hm_nn, hneg]
private lemma zmod4_flow_case2 {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hsim : (a + b) / 2 + c ≤ π) (hc_gt : π / 2 < c) (hp0_flow : 0 ≤ 2 * z4p0 a b c - z4d0 a b c) (haY_nn : 0 ≤ 2 * z4Y a b + z4dM a b) (hDbit_nn : 0 ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) : 0 ≤ ((2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) + (if z4p0 a b c = 0 ∨ z4p2 a b c = 0 then 0 else (2 * z4p0 a b c - z4d0 a b c) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4M a b / z4p2 a b c)) + (if z4p1 a b c = 0 ∨ z4p3 a b c = 0 then 0 else (2 * z4p1 a b c - z4d1 a b c) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4Y a b / z4p3 a b c)) := by
  have ha_pi : a ≤ π := (by linarith only [hb0, hsim, hc_gt]); have hb_pi : b ≤ π := (by linarith only [ha0, hsim, hc_gt]); have hc_pi : c ≤ π := (by linarith only [ha0, hb0, hsim]); have hca : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha0, Real.pi_pos], by linarith only [ha_pi]⟩; have hcb : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hb0, Real.pi_pos], by linarith only [hb_pi]⟩
  have hsa : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [ha0]) (by linarith only [ha_pi, Real.pi_pos]); have hsb : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hb0]) (by linarith only [hb_pi, Real.pi_pos]); have hsc : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hc_gt, Real.pi_pos]) hc_pi
  have hMY : z4M a b + z4Y a b = 1 := (by unfold z4M z4Y; linarith only [Real.sin_sq_add_cos_sq (a / 2), Real.sin_sq_add_cos_sq (b / 2)]); have hY0 : 0 ≤ z4Y a b := (by unfold z4Y; positivity); have hp02 : z4p0 a b c + z4p2 a b c = z4M a b := (by unfold z4p0 z4p2 z4M; ring); have hp13 : z4p1 a b c + z4p3 a b c = z4Y a b := (by unfold z4p1 z4p3 z4Y; ring); have hd02 : z4d0 a b c + z4d2 a b c = z4dM a b := by unfold z4d0 z4d2 z4dM; ring
  have hd13 : z4d1 a b c + z4d3 a b c = -z4dM a b := (by unfold z4d1 z4d3 z4dM; ring); have haM_nn : 0 ≤ 2 * z4M a b - z4dM a b := by have h1 : 0 ≤ z4M a b := (by unfold z4M; positivity); have h2 : 0 ≤ a / 2 * Real.cos (a / 2) * Real.sin (a / 2) + b / 2 * Real.cos (b / 2) * Real.sin (b / 2) := (by positivity); have h3 : z4dM a b ≤ 0 := (by unfold z4dM; linarith only [h2]); linarith only [h1, h3]
  set u := c - π / 2; have hu0 : 0 < u := (by dsimp [u]; linarith only [hc_gt]); have hu1 : u ≤ π / 2 := (by dsimp [u]; linarith only [hc_pi]); have hcos_c : Real.cos c = -Real.sin u := (by rw [show c = u + π / 2 by dsimp [u]; ring, Real.cos_add_pi_div_two]); have hDT0_nn : 0 ≤ if z4p0 a b c = 0 ∨ z4p2 a b c = 0 then 0 else (2 * z4p0 a b c - z4d0 a b c) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4M a b / z4p2 a b c) := by
    split_ifs with h02
    · exact le_rfl
    · push Not at h02
      have hp0p : 0 < z4p0 a b c := lt_of_le_of_ne (by unfold z4p0; nlinarith only [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), Real.neg_one_le_cos c, mul_nonneg hca hcb]) (Ne.symm h02.1); have hp2p : 0 < z4p2 a b c := lt_of_le_of_ne (by unfold z4p2; nlinarith only [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), Real.cos_le_one c, mul_nonneg hca hcb]) (Ne.symm h02.2); have hMp : 0 < z4M a b := by linarith only [hp0p, hp2p, hp02]
      have hp2_ge : z4p0 a b c ≤ z4p2 a b c := by unfold z4p0 z4p2; rw [hcos_c]; nlinarith only [mul_nonneg (mul_nonneg hca hcb) (Real.sin_nonneg_of_nonneg_of_le_pi hu0.le (by linarith only [hu1, Real.pi_pos]))]
      have hrew0 : (2 * z4p0 a b c - z4d0 a b c) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4M a b / z4p2 a b c) = (2 * z4M a b - z4dM a b) * log (z4M a b / z4p2 a b c) + (2 * z4p0 a b c - z4d0 a b c) * log (z4p2 a b c / z4p0 a b c) := by rw [log_div hMp.ne' hp0p.ne', log_div hMp.ne' hp2p.ne', log_div hp2p.ne' hp0p.ne', ← hp02, ← hd02]; ring
      rw [hrew0]; exact add_nonneg (mul_nonneg haM_nn (log_nonneg ((one_le_div hp2p).mpr (by linarith only [hp0p, hp02])))) (mul_nonneg hp0_flow (log_nonneg ((one_le_div hp0p).mpr hp2_ge)))
  have hY_le_half : z4Y a b ≤ 1 / 2 := by have hab_half : a / 2 + b / 2 ≤ π / 2 := (by linarith only [hsim, hc_gt]); have hsb_le : Real.sin (b / 2) ≤ Real.cos (a / 2) := (by rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hb0, Real.pi_pos]) (by linarith only [ha0, Real.pi_pos]) (by linarith only [hab_half])); unfold z4Y; nlinarith only [hsb, hsb_le, Real.sin_sq_add_cos_sq (a / 2)]
  have hDbit_lb : 2 * z4Y a b ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b)) := by
    have hMp : 0 < z4M a b := by linarith only [hMY, hY_le_half]
    rcases hY0.eq_or_lt with hY0' | hYp
    · (conv_lhs => rw [← hY0']); rw [mul_zero]; exact hDbit_nn
    · have hlog_le : -log (z4M a b) ≤ -log (z4Y a b) := neg_le_neg (log_le_log hYp (by linarith only [hMY, hY_le_half]))
      have hsum : (2 * z4M a b - z4dM a b) + (2 * z4Y a b + z4dM a b) = 2 := (by linarith only [hMY]); have hm := mul_le_mul_of_nonneg_left hlog_le haY_nn; have h1 : 2 * (-log (z4M a b)) ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b)) := by
        have hlin : (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4M a b)) = 2 * (-log (z4M a b)) := (by linear_combination (-log (z4M a b)) * hsum); linarith only [hm, hlin]
      have h2 : z4Y a b ≤ -log (z4M a b) := (by linarith only [log_le_sub_one_of_pos hMp, hMY]); linarith only [h1, h2]
  suffices h1 : 0 ≤ ((2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) + (if z4p1 a b c = 0 ∨ z4p3 a b c = 0 then 0 else (2 * z4p1 a b c - z4d1 a b c) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4Y a b / z4p3 a b c)) by linarith only [h1, hDT0_nn]
  split_ifs with h13
  · linarith only [hDbit_nn]
  · push Not at h13
    have hp1p : 0 < z4p1 a b c := lt_of_le_of_ne (by unfold z4p1; nlinarith only [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), hsc, mul_nonneg hsa hsb]) (Ne.symm h13.1); have hp3p : 0 < z4p3 a b c := lt_of_le_of_ne (by unfold z4p3; nlinarith only [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), Real.sin_le_one c, mul_nonneg hsa hsb]) (Ne.symm h13.2); have hYp : 0 < z4Y a b := by linarith only [hp1p, hp3p, hp13]
    have hp1_ge : z4p3 a b c ≤ z4p1 a b c := (by unfold z4p1 z4p3; nlinarith only [mul_nonneg (mul_nonneg hsa hsb) hsc]); have hrew1 : (2 * z4p1 a b c - z4d1 a b c) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4Y a b / z4p3 a b c) = (2 * z4Y a b + z4dM a b) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4p1 a b c / z4p3 a b c) := by
      have hdM_eq : z4dM a b = -(z4d1 a b c + z4d3 a b c) := (by linarith only [hd13]); rw [log_div hYp.ne' hp1p.ne', log_div hYp.ne' hp3p.ne', log_div hp1p.ne' hp3p.ne', ← hp13, hdM_eq]; ring
    rw [hrew1]; have hlog_Y1 : 0 ≤ log (z4Y a b / z4p1 a b c) := log_nonneg ((one_le_div hp1p).mpr (by linarith only [hp3p, hp13])); have hlog_13 : 0 ≤ log (z4p1 a b c / z4p3 a b c) := log_nonneg ((one_le_div hp3p).mpr hp1_ge); by_cases ha3 : 0 ≤ 2 * z4p3 a b c - z4d3 a b c
    · linarith only [hDbit_nn, mul_nonneg haY_nn hlog_Y1, mul_nonneg ha3 hlog_13]
    · exact z4_case2_neg_branch ha0 hb0 ha_pi hb_pi hc_gt hc_pi hp1p hp3p hY0 haY_nn hDbit_lb hlog_Y1 hlog_13
private lemma z4p0_nonneg (a b c : ℝ) : 0 ≤ z4p0 a b c := by unfold z4p0; nlinarith only [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), sq_nonneg (Real.cos (a / 2) + Real.cos (b / 2)), Real.neg_one_le_cos c, Real.cos_le_one c]
private lemma z4p2_nonneg (a b c : ℝ) : 0 ≤ z4p2 a b c := by unfold z4p2; nlinarith only [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), sq_nonneg (Real.cos (a / 2) + Real.cos (b / 2)), Real.neg_one_le_cos c, Real.cos_le_one c]
private lemma z4p1_nonneg (a b c : ℝ) : 0 ≤ z4p1 a b c := by unfold z4p1; nlinarith only [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), sq_nonneg (Real.sin (a / 2) + Real.sin (b / 2)), Real.neg_one_le_sin c, Real.sin_le_one c]
private lemma z4p3_nonneg (a b c : ℝ) : 0 ≤ z4p3 a b c := by unfold z4p3; nlinarith only [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), sq_nonneg (Real.sin (a / 2) + Real.sin (b / 2)), Real.neg_one_le_sin c, Real.sin_le_one c]
private lemma hasDerivAt_z4p0 (a b c : ℝ) : HasDerivAt (fun t => z4p0 (t * a) (t * b) (t * c)) (z4d0 a b c) 1 := by
  have hfn : (fun t => z4p0 (t * a) (t * b) (t * c)) = fun t => (Real.cos (t * (a / 2)) ^ 2 + Real.cos (t * (b / 2)) ^ 2 + 2 * Real.cos (t * (a / 2)) * Real.cos (t * (b / 2)) * Real.cos (t * c)) / 4 := funext fun t => by unfold z4p0; simp only [mul_div_assoc]
  rw [hfn]; exact ((((hd_cos_mul 1 (a / 2)).pow 2).fun_add ((hd_cos_mul 1 (b / 2)).pow 2)).fun_add (((((hd_cos_mul 1 (a / 2)).const_mul 2).fun_mul (hd_cos_mul 1 (b / 2))).fun_mul (hd_cos_mul 1 c)))).div_const 4 |>.congr_deriv (by unfold z4d0; simp only [one_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
private lemma hasDerivAt_z4p2 (a b c : ℝ) : HasDerivAt (fun t => z4p2 (t * a) (t * b) (t * c)) (z4d2 a b c) 1 := by
  have hfn : (fun t => z4p2 (t * a) (t * b) (t * c)) = fun t => (Real.cos (t * (a / 2)) ^ 2 + Real.cos (t * (b / 2)) ^ 2 - 2 * Real.cos (t * (a / 2)) * Real.cos (t * (b / 2)) * Real.cos (t * c)) / 4 := funext fun t => by unfold z4p2; simp only [mul_div_assoc]
  rw [hfn]; exact ((((hd_cos_mul 1 (a / 2)).pow 2).fun_add ((hd_cos_mul 1 (b / 2)).pow 2)).fun_sub (((((hd_cos_mul 1 (a / 2)).const_mul 2).fun_mul (hd_cos_mul 1 (b / 2))).fun_mul (hd_cos_mul 1 c)))).div_const 4 |>.congr_deriv (by unfold z4d2; simp only [one_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
private lemma hasDerivAt_z4p1 (a b c : ℝ) : HasDerivAt (fun t => z4p1 (t * a) (t * b) (t * c)) (z4d1 a b c) 1 := by
  have hfn : (fun t => z4p1 (t * a) (t * b) (t * c)) = fun t => (Real.sin (t * (a / 2)) ^ 2 + Real.sin (t * (b / 2)) ^ 2 + 2 * Real.sin (t * (a / 2)) * Real.sin (t * (b / 2)) * Real.sin (t * c)) / 4 := funext fun t => by unfold z4p1; simp only [mul_div_assoc]
  rw [hfn]; exact ((((hd_sin_mul 1 (a / 2)).pow 2).fun_add ((hd_sin_mul 1 (b / 2)).pow 2)).fun_add (((((hd_sin_mul 1 (a / 2)).const_mul 2).fun_mul (hd_sin_mul 1 (b / 2))).fun_mul (hd_sin_mul 1 c)))).div_const 4 |>.congr_deriv (by unfold z4d1; simp only [one_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
private lemma hasDerivAt_z4p3 (a b c : ℝ) : HasDerivAt (fun t => z4p3 (t * a) (t * b) (t * c)) (z4d3 a b c) 1 := by
  have hfn : (fun t => z4p3 (t * a) (t * b) (t * c)) = fun t => (Real.sin (t * (a / 2)) ^ 2 + Real.sin (t * (b / 2)) ^ 2 - 2 * Real.sin (t * (a / 2)) * Real.sin (t * (b / 2)) * Real.sin (t * c)) / 4 := funext fun t => by unfold z4p3; simp only [mul_div_assoc]
  rw [hfn]; exact ((((hd_sin_mul 1 (a / 2)).pow 2).fun_add ((hd_sin_mul 1 (b / 2)).pow 2)).fun_sub (((((hd_sin_mul 1 (a / 2)).const_mul 2).fun_mul (hd_sin_mul 1 (b / 2))).fun_mul (hd_sin_mul 1 c)))).div_const 4 |>.congr_deriv (by unfold z4d3; simp only [one_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
private lemma zmod4_flow_core {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha_pi : a ≤ π) (hb_pi : b ≤ π) (hsim : (a + b) / 2 + c ≤ π) (hp0_flow : 0 ≤ 2 * z4p0 a b c - z4d0 a b c) : 0 ≤ (2 * z4p0 a b c - z4d0 a b c) * (-log (z4p0 a b c)) + (2 * z4p2 a b c - z4d2 a b c) * (-log (z4p2 a b c)) + (2 * z4p1 a b c - z4d1 a b c) * (-log (z4p1 a b c)) + (2 * z4p3 a b c - z4d3 a b c) * (-log (z4p3 a b c)) := by
  have hc_pi : c ≤ π := (by linarith only [ha0, hb0, hsim]); have hca : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩; have hcb : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩; have hsa : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsb : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have hsc : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi hc0 hc_pi; have hMY : z4M a b + z4Y a b = 1 := (by unfold z4M z4Y; linarith [Real.sin_sq_add_cos_sq (a / 2), Real.sin_sq_add_cos_sq (b / 2)]); have hM0 : 0 ≤ z4M a b := (by unfold z4M; positivity); have hY0 : 0 ≤ z4Y a b := by unfold z4Y; positivity
  have hp02 : z4p0 a b c + z4p2 a b c = z4M a b := (by unfold z4p0 z4p2 z4M; ring); have hp13 : z4p1 a b c + z4p3 a b c = z4Y a b := (by unfold z4p1 z4p3 z4Y; ring); have hd02 : z4d0 a b c + z4d2 a b c = z4dM a b := (by unfold z4d0 z4d2 z4dM; ring); have hd13 : z4d1 a b c + z4d3 a b c = -z4dM a b := by unfold z4d1 z4d3 z4dM; ring
  have hp0_nn : 0 ≤ z4p0 a b c := (by unfold z4p0; nlinarith [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), Real.neg_one_le_cos c, mul_nonneg hca hcb]); have hp2_nn : 0 ≤ z4p2 a b c := (by unfold z4p2; nlinarith [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2)), Real.cos_le_one c, mul_nonneg hca hcb]); have hp1_nn : 0 ≤ z4p1 a b c := by unfold z4p1; nlinarith [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), hsc, mul_nonneg hsa hsb]
  have hp3_nn : 0 ≤ z4p3 a b c := (by unfold z4p3; nlinarith [sq_nonneg (Real.sin (a / 2) - Real.sin (b / 2)), Real.sin_le_one c, mul_nonneg hsa hsb]); have hdM_np : z4dM a b ≤ 0 := (by unfold z4dM; have : 0 ≤ a / 2 * Real.cos (a / 2) * Real.sin (a / 2) + b / 2 * Real.cos (b / 2) * Real.sin (b / 2) := (by positivity); linarith only [this]); have haM_nn : 0 ≤ 2 * z4M a b - z4dM a b := by linarith only [hM0, hdM_np]
  have haY_nn : 0 ≤ 2 * z4Y a b + z4dM a b := z4_haY_nn ha0 hb0 ha_pi hb_pi; have hzero_d : ∀ (r dr : ℝ) (f : ℝ → ℝ), (∀ t, 0 ≤ f t) → HasDerivAt f dr 1 → f 1 = r → r = 0 → dr = 0 := fun r dr f hf hdf h1 hr0 => (by have hmin : IsLocalMin f 1 := Filter.Eventually.of_forall fun t => (by change f 1 ≤ f t; rw [h1, hr0]; exact hf t); exact hmin.hasDerivAt_eq_zero hdf); have hlogM_nn : 0 ≤ -log (z4M a b) := by
    rcases hM0.eq_or_lt with h0 | hpos
    · rw [← h0, log_zero, neg_zero]
    · exact neg_nonneg.mpr (log_nonpos hpos.le (by linarith only [hMY, hY0]))
  have hlogY_nn : 0 ≤ -log (z4Y a b) := by
    rcases hY0.eq_or_lt with h0 | hpos
    · rw [← h0, log_zero, neg_zero]
    · exact neg_nonneg.mpr (log_nonpos hpos.le (by linarith only [hMY, hM0]))
  have hsplit : ∀ (q1 q2 dq1 dq2 S dS : ℝ), 0 ≤ q1 → 0 ≤ q2 → q1 + q2 = S → dq1 + dq2 = dS → (q1 = 0 → dq1 = 0) → (q2 = 0 → dq2 = 0) → (2 * q1 - dq1) * (-log q1) + (2 * q2 - dq2) * (-log q2) = (2 * S - dS) * (-log S) + (if q1 = 0 ∨ q2 = 0 then 0 else (2 * q1 - dq1) * log (S / q1) + (2 * q2 - dq2) * log (S / q2)) := fun q1 q2 dq1 dq2 S dS hq1 hq2 hS hdS hz1 hz2 => by
    by_cases h12 : q1 = 0 ∨ q2 = 0
    · rw [if_pos h12, add_zero]; rcases h12 with rfl | rfl
      · have hd := hz1 rfl; subst hd; simp [show S = q2 by linarith only [hS], show dS = dq2 by linarith only [hdS]]
      · have hd := hz2 rfl; subst hd; simp [show S = q1 by linarith only [hS], show dS = dq1 by linarith only [hdS]]
    · rw [if_neg h12]; push Not at h12; have hp1 : 0 < q1 := lt_of_le_of_ne hq1 (Ne.symm h12.1); have hp2 : 0 < q2 := lt_of_le_of_ne hq2 (Ne.symm h12.2); have hSp : 0 < S := by linarith only [hp1, hp2, hS]
      rw [log_div hSp.ne' hp1.ne', log_div hSp.ne' hp2.ne', ← hS, ← hdS]; ring
  have hz_p0 : z4p0 a b c = 0 → z4d0 a b c = 0 := hzero_d _ _ (fun t => z4p0 (t * a) (t * b) (t * c)) (fun t => z4p0_nonneg _ _ _) (hasDerivAt_z4p0 a b c) (by rw [one_mul, one_mul, one_mul]); have hz_p2 : z4p2 a b c = 0 → z4d2 a b c = 0 := hzero_d _ _ (fun t => z4p2 (t * a) (t * b) (t * c)) (fun t => z4p2_nonneg _ _ _) (hasDerivAt_z4p2 a b c) (by rw [one_mul, one_mul, one_mul])
  have hz_p1 : z4p1 a b c = 0 → z4d1 a b c = 0 := hzero_d _ _ (fun t => z4p1 (t * a) (t * b) (t * c)) (fun t => z4p1_nonneg _ _ _) (hasDerivAt_z4p1 a b c) (by rw [one_mul, one_mul, one_mul]); have hz_p3 : z4p3 a b c = 0 → z4d3 a b c = 0 := hzero_d _ _ (fun t => z4p3 (t * a) (t * b) (t * c)) (fun t => z4p3_nonneg _ _ _) (hasDerivAt_z4p3 a b c) (by rw [one_mul, one_mul, one_mul]); have hsp02 := hsplit _ _ _ _ _ _ hp0_nn hp2_nn hp02 hd02 hz_p0 hz_p2
  have hsp13 := hsplit _ _ _ _ _ _ hp1_nn hp3_nn hp13 hd13 hz_p1 hz_p3; have hDbit_nn : 0 ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b)) := add_nonneg (mul_nonneg haM_nn hlogM_nn) (mul_nonneg haY_nn hlogY_nn); have hDbit_lb : 2 * z4M a b * (-log (z4M a b)) ≤ (2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b)) := by nlinarith only [hdM_np, hlogM_nn, mul_nonneg haY_nn hlogY_nn]
  have htot : (2 * z4p0 a b c - z4d0 a b c) * (-log (z4p0 a b c)) + (2 * z4p2 a b c - z4d2 a b c) * (-log (z4p2 a b c)) + (2 * z4p1 a b c - z4d1 a b c) * (-log (z4p1 a b c)) + (2 * z4p3 a b c - z4d3 a b c) * (-log (z4p3 a b c)) = ((2 * z4M a b - z4dM a b) * (-log (z4M a b)) + (2 * z4Y a b + z4dM a b) * (-log (z4Y a b))) +
      (if z4p0 a b c = 0 ∨ z4p2 a b c = 0 then 0 else (2 * z4p0 a b c - z4d0 a b c) * log (z4M a b / z4p0 a b c) + (2 * z4p2 a b c - z4d2 a b c) * log (z4M a b / z4p2 a b c)) +
      (if z4p1 a b c = 0 ∨ z4p3 a b c = 0 then 0 else (2 * z4p1 a b c - z4d1 a b c) * log (z4Y a b / z4p1 a b c) + (2 * z4p3 a b c - z4d3 a b c) * log (z4Y a b / z4p3 a b c)) := by
    rw [sub_neg_eq_add] at hsp13; linarith only [hsp02, hsp13]
  rw [htot]; by_cases hc_half : c ≤ π / 2
  · linarith only [zmod4_case1_DT1_nn ha0 hb0 hc0 ha_pi hb_pi hc_half, zmod4_case1_DT0_nn ha0 hb0 hc0 ha_pi hb_pi hc_half hDbit_nn hDbit_lb]
  · push Not at hc_half; exact zmod4_flow_case2 ha0 hb0 hsim hc_half hp0_flow haY_nn hDbit_nn
private lemma zmod4_norm_sq_formulas (φ : ZMod 4 → ℝ) (t : ℝ) : let a0 := φ 2 - φ 0; let b0 := φ 3 - φ 1; let c0 := (φ 1 + φ 3 - φ 0 - φ 2) / 2
    ‖fG (fun x => expI (t * φ x)) (zmod4Char 0)‖ ^ 2 = (Real.cos (t * (a0 / 2)) ^ 2 + Real.cos (t * (b0 / 2)) ^ 2 + 2 * Real.cos (t * (a0 / 2)) * Real.cos (t * (b0 / 2)) * Real.cos (t * c0)) / 4 ∧
    ‖fG (fun x => expI (t * φ x)) (zmod4Char 2)‖ ^ 2 = (Real.cos (t * (a0 / 2)) ^ 2 + Real.cos (t * (b0 / 2)) ^ 2 - 2 * Real.cos (t * (a0 / 2)) * Real.cos (t * (b0 / 2)) * Real.cos (t * c0)) / 4 ∧
    ‖fG (fun x => expI (t * φ x)) (zmod4Char 1)‖ ^ 2 = (Real.sin (t * (a0 / 2)) ^ 2 + Real.sin (t * (b0 / 2)) ^ 2 + 2 * Real.sin (t * (a0 / 2)) * Real.sin (t * (b0 / 2)) * Real.sin (t * c0)) / 4 ∧
    ‖fG (fun x => expI (t * φ x)) (zmod4Char 3)‖ ^ 2 = (Real.sin (t * (a0 / 2)) ^ 2 + Real.sin (t * (b0 / 2)) ^ 2 - 2 * Real.sin (t * (a0 / 2)) * Real.sin (t * (b0 / 2)) * Real.sin (t * c0)) / 4 := by
  intro a0 b0 c0; have hsum4 : ∀ f : ZMod 4 → ℂ, ∑ x : ZMod 4, f x = f 0 + f 1 + f 2 + f 3 := fun f => by have h4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := (by decide); rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hcard4 : (Fintype.card (ZMod 4) : ℂ) = 4 := (by norm_num); have hnsq : ∀ z : ℂ, ‖(4 : ℂ)⁻¹ * z‖ ^ 2 = (z.re ^ 2 + z.im ^ 2) / 16 := fun z => (by rw [norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring); have hexp_re : ∀ θ : ℝ, (expI θ).re = Real.cos θ := expI_re
  have hexp_im : ∀ θ : ℝ, (expI θ).im = Real.sin θ := fun θ => (by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]); set p0 := t * φ 0; set p1 := t * φ 1; set p2 := t * φ 2; set p3 := t * φ 3; set m0 := (p0 + p2) / 2; set m1 := (p1 + p3) / 2; set α := t * (a0 / 2); set β := t * (b0 / 2); set γ := t * c0; have hp0 : p0 = m0 - α := by dsimp [m0, α, a0, p0, p2]; ring
  have hp2 : p2 = m0 + α := (by dsimp [m0, α, a0, p0, p2]; ring); have hp1 : p1 = m1 - β := (by dsimp [m1, β, b0, p1, p3]; ring); have hp3 : p3 = m1 + β := (by dsimp [m1, β, b0, p1, p3]; ring); have hm10 : m1 - m0 = γ := (by dsimp [m0, m1, γ, c0, p0, p1, p2, p3]; ring); have hadd_cos : ∀ m x : ℝ, Real.cos (m - x) + Real.cos (m + x) = 2 * Real.cos m * Real.cos x := fun m x => by rw [Real.cos_sub, Real.cos_add]; ring
  have hadd_sin : ∀ m x : ℝ, Real.sin (m - x) + Real.sin (m + x) = 2 * Real.sin m * Real.cos x := fun m x => (by rw [Real.sin_sub, Real.sin_add]; ring); have hsub_cos : ∀ m x : ℝ, Real.cos (m - x) - Real.cos (m + x) = 2 * Real.sin m * Real.sin x := fun m x => (by rw [Real.cos_sub, Real.cos_add]; ring); have hsub_sin : ∀ m x : ℝ, Real.sin (m - x) - Real.sin (m + x) = -2 * Real.cos m * Real.sin x := fun m x => by rw [Real.sin_sub, Real.sin_add]; ring
  have hnorm_sum_even : ∀ (s : ℝ), ((Real.cos p0 + Real.cos p2 + s * (Real.cos p1 + Real.cos p3)) ^ 2 + (Real.sin p0 + Real.sin p2 + s * (Real.sin p1 + Real.sin p3)) ^ 2) / 16 = (Real.cos α ^ 2 + s ^ 2 * Real.cos β ^ 2 + 2 * s * Real.cos α * Real.cos β * Real.cos γ) / 4 := fun s => by
    rw [hp0, hp2, hp1, hp3, hadd_cos m0 α, hadd_cos m1 β, hadd_sin m0 α, hadd_sin m1 β]; have hsq0 := Real.sin_sq_add_cos_sq m0; have hsq1 := Real.sin_sq_add_cos_sq m1; have hcd := Real.cos_sub m1 m0; rw [hm10] at hcd; linear_combination (Real.cos α ^ 2 / 4) * hsq0 + (s ^ 2 * Real.cos β ^ 2 / 4) * hsq1 - (s * Real.cos α * Real.cos β / 2) * hcd
  have hnorm_sum_odd : ∀ (s : ℝ), ((Real.cos p0 - Real.cos p2 + s * (Real.sin p1 - Real.sin p3)) ^ 2 + (Real.sin p0 - Real.sin p2 - s * (Real.cos p1 - Real.cos p3)) ^ 2) / 16 = (Real.sin α ^ 2 + s ^ 2 * Real.sin β ^ 2 + 2 * s * Real.sin α * Real.sin β * Real.sin γ) / 4 := fun s => by
    rw [hp0, hp2, hp1, hp3, hsub_cos m0 α, hsub_cos m1 β, hsub_sin m0 α, hsub_sin m1 β]; have hsq0 := Real.sin_sq_add_cos_sq m0; have hsq1 := Real.sin_sq_add_cos_sq m1; have hsd := Real.sin_sub m1 m0; rw [hm10] at hsd; linear_combination (Real.sin α ^ 2 / 4) * hsq0 + (s ^ 2 * Real.sin β ^ 2 / 4) * hsq1 - (s * Real.sin α * Real.sin β / 2) * hsd
  have hval : (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧ (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := (by decide); have hfv : (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3 := (by decide); refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fG; rw [hcard4, hsum4, hnsq]; simp only [zmod4Char, AddChar.coe_mk, hfv, zero_mul, pow_zero, star_one, mul_one, Complex.add_re, Complex.add_im, hexp_re, hexp_im]; have h := hnorm_sum_even 1; convert h using 2 <;> ring
  · unfold fG; rw [hcard4, hsum4, hnsq]
    have h2 : ∀ z0 z1 z2 z3 : ℂ, z0 * star (Complex.I ^ (2 * 0)) + z1 * star (Complex.I ^ (2 * 1)) + z2 * star (Complex.I ^ (2 * 2)) + z3 * star (Complex.I ^ (2 * 3)) = z0 + z2 - (z1 + z3) := fun z0 z1 z2 z3 => by
      have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq; have h4 : (Complex.I : ℂ) ^ 4 = 1 := (by norm_num); have h6 : (Complex.I : ℂ) ^ 6 = -1 := (by rw [show (6 : ℕ) = 4 + 2 by norm_num, pow_add, h4, hi2]; ring); simp only [mul_zero, mul_one, pow_zero, show 2 * 2 = 4 by norm_num, show 2 * 3 = 6 by norm_num, hi2, h4, h6, star_one, star_neg]; ring
    simp only [zmod4Char, AddChar.coe_mk, hval, hfv]; rw [h2]; simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, hexp_re, hexp_im]; have h := hnorm_sum_even (-1); convert h using 2 <;> ring
  · unfold fG; rw [hcard4, hsum4, hnsq]
    have h1 : ∀ z0 z1 z2 z3 : ℂ, z0 * star (Complex.I ^ (1 * 0)) + z1 * star (Complex.I ^ (1 * 1)) + z2 * star (Complex.I ^ (1 * 2)) + z3 * star (Complex.I ^ (1 * 3)) = (z0 - z2) - Complex.I * (z1 - z3) := fun z0 z1 z2 z3 => by have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq; have hi3 : (Complex.I : ℂ) ^ 3 = -Complex.I := (by rw [pow_succ, hi2]; ring); simp only [one_mul, pow_zero, pow_one, hi2, hi3, star_one, star_neg, Complex.star_def, Complex.conj_I]; ring
    simp only [zmod4Char, AddChar.coe_mk, hval, hfv]; rw [h1]; simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, sub_neg_eq_add, hexp_re, hexp_im]; have h := hnorm_sum_odd 1; convert h using 2 <;> ring
  · unfold fG; rw [hcard4, hsum4, hnsq]
    have h3 : ∀ z0 z1 z2 z3 : ℂ, z0 * star (Complex.I ^ (3 * 0)) + z1 * star (Complex.I ^ (3 * 1)) + z2 * star (Complex.I ^ (3 * 2)) + z3 * star (Complex.I ^ (3 * 3)) = (z0 - z2) + Complex.I * (z1 - z3) := fun z0 z1 z2 z3 => by
      have hi2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq; have hi3 : (Complex.I : ℂ) ^ 3 = -Complex.I := (by rw [pow_succ, hi2]; ring); have hi6 : (Complex.I : ℂ) ^ 6 = -1 := (by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hi2]; norm_num); have hi9 : (Complex.I : ℂ) ^ 9 = Complex.I := by rw [show (9 : ℕ) = 2 * 4 + 1 by norm_num, pow_add, pow_mul, hi2]; norm_num
      simp only [mul_zero, mul_one, show 3 * 2 = 6 by norm_num, show 3 * 3 = 9 by norm_num, pow_zero, hi3, hi6, hi9, star_one, star_neg, Complex.star_def, Complex.conj_I]; ring
    simp only [zmod4Char, AddChar.coe_mk, hval, hfv]; rw [h3]; simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, hexp_re, hexp_im]; have h := hnorm_sum_odd (-1); convert h using 2 <;> ring
private lemma zmod4_p0_cos_flow (φ : ZMod 4 → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : let a := |φ 2 - φ 0|; let b := |φ 3 - φ 1|; let c := |(φ 1 + φ 3 - φ 0 - φ 2) / 2|
    0 ≤ 2 * z4p0 a b c - z4d0 a b c := by
  intro a b c; have hcos_abs : ∀ t x : ℝ, Real.cos (t * |x| / 2) = Real.cos (t * (x / 2)) := fun t x => by
    rw [mul_div_assoc]; rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; rw [show t * (-x / 2) = -(t * (x / 2)) by ring, Real.cos_neg]
  have hcos_abs1 : ∀ t x : ℝ, Real.cos (t * |x|) = Real.cos (t * x) := fun t x => by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; rw [show t * -x = -(t * x) by ring, Real.cos_neg]
  have hp0_eq_cos : ∀ s : ℝ, z4p0 (s * a) (s * b) (s * c) = (Fintype.card (ZMod 4) : ℝ)⁻¹ ^ 2 * ∑ x : ZMod 4, ∑ y : ZMod 4, Real.cos (s * (φ x - φ y)) := fun s => by
    have hq0 : z4p0 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 0)‖ ^ 2 := (by rw [(zmod4_norm_sq_formulas φ s).1]; dsimp [a, b, c]; unfold z4p0; rw [hcos_abs, hcos_abs, hcos_abs1]); rw [hq0]; set N : ℝ := (Fintype.card (ZMod 4) : ℝ); have hC : ((‖fG (fun x => expI (s * φ x)) (zmod4Char 0)‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ 2 * ∑ x : ZMod 4, ∑ y : ZMod 4, expI (s * (φ x - φ y)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; have hf1 : fG (fun x => expI (s * φ x)) (zmod4Char 0) = (N : ℂ)⁻¹ * ∑ x : ZMod 4, expI (s * φ x) := (by unfold fG; simp [zmod4Char, N]); have hf2 : star (fG (fun x => expI (s * φ x)) (zmod4Char 0)) = (N : ℂ)⁻¹ * ∑ y : ZMod 4, star (expI (s * φ y)) := by rw [hf1, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum]
      rw [hf2, hf1]; calc ((N : ℂ)⁻¹ * ∑ x, expI (s * φ x)) * ((N : ℂ)⁻¹ * ∑ y, star (expI (s * φ y)))
          = ((N : ℂ)⁻¹) ^ 2 * ((∑ x, expI (s * φ x)) * (∑ y, star (expI (s * φ y)))) := by rw [sq]; ring
        _ = ((N : ℂ)⁻¹) ^ 2 * ∑ x, ∑ y, expI (s * (φ x - φ y)) := by congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; rw [← expI_neg, ← expI_add]; congr 1; ring
    have hre := congrArg Complex.re hC; simp only [Complex.ofReal_re] at hre; rw [hre]; rw [Complex.mul_re, ← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun y _ => expI_re _
  have hd_p0_cos : z4d0 a b c = (Fintype.card (ZMod 4) : ℝ)⁻¹ ^ 2 * ∑ x : ZMod 4, ∑ y : ZMod 4, -((φ x - φ y) * Real.sin (φ x - φ y)) := by
    have hd2 : HasDerivAt (fun s => z4p0 (s * a) (s * b) (s * c)) ((Fintype.card (ZMod 4) : ℝ)⁻¹ ^ 2 * ∑ x : ZMod 4, ∑ y : ZMod 4, -((φ x - φ y) * Real.sin (φ x - φ y))) 1 := by
      rw [show (fun s => z4p0 (s * a) (s * b) (s * c)) = fun s => (Fintype.card (ZMod 4) : ℝ)⁻¹ ^ 2 * ∑ x : ZMod 4, ∑ y : ZMod 4, Real.cos (s * (φ x - φ y)) from funext hp0_eq_cos]; refine (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (hd_cos_mul 1 (φ x - φ y)).congr_deriv (by rw [one_mul]; ring)).const_mul _
    exact (hasDerivAt_z4p0 a b c).unique hd2
  have h := thm_p0_flow (ZMod 4) φ hφ; dsimp only at h; have h1 := hp0_eq_cos 1; simp only [one_mul] at h1; rw [h1, hd_p0_cos]; linarith
private lemma zmod4_sq_bound (φ : ZMod 4 → ℝ) (k : Fin 4) (q : ℝ → ℝ) (hq : ∀ t, q t = ‖fG (fun x => expI (t * φ x)) (zmod4Char k)‖ ^ 2) (h0 : q 1 = 0) : ∃ C, ∀ᶠ h in nhds (0 : ℝ), q (1 + h) ≤ C * |h| ^ 2 := by
  have hq_fn : q = fun t => ‖(Fintype.card (ZMod 4) : ℂ)⁻¹ * ∑ x : ZMod 4, expI (t * φ x) * star (zmod4Char k x)‖ ^ 2 := funext fun t => (by rw [hq t]; rfl); rw [hq_fn] at h0 ⊢; exact expI_lincomb_sq_bound (Fintype.card (ZMod 4) : ℂ)⁻¹ φ (fun x => star (zmod4Char k x)) h0
private lemma zmod4_q_eq_norm_sq (φ : ZMod 4 → ℝ) : let a := |φ 2 - φ 0|; let b := |φ 3 - φ 1|; let c := |(φ 1 + φ 3 - φ 0 - φ 2) / 2|
    (∀ s, z4p0 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 0)‖ ^ 2) ∧
    (∀ s, z4p2 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 2)‖ ^ 2) ∧
    ((∀ s, z4p1 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 1)‖ ^ 2 ∧ z4p3 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 3)‖ ^ 2) ∨ (∀ s, z4p1 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 3)‖ ^ 2 ∧ z4p3 (s * a) (s * b) (s * c) = ‖fG (fun x => expI (s * φ x)) (zmod4Char 1)‖ ^ 2)) := by
  intro a b c; let a0 := φ 2 - φ 0; let b0 := φ 3 - φ 1; let c0 := (φ 1 + φ 3 - φ 0 - φ 2) / 2; have hcos_abs : ∀ t x : ℝ, Real.cos (t * |x| / 2) = Real.cos (t * (x / 2)) := fun t x => by
    rw [mul_div_assoc]; rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; rw [show t * (-x / 2) = -(t * (x / 2)) by ring, Real.cos_neg]
  have hcos_abs1 : ∀ t x : ℝ, Real.cos (t * |x|) = Real.cos (t * x) := fun t x => by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; rw [show t * -x = -(t * x) by ring, Real.cos_neg]
  have hsin_sq_abs : ∀ t x : ℝ, Real.sin (t * |x| / 2) ^ 2 = Real.sin (t * (x / 2)) ^ 2 := fun t x => by
    rw [mul_div_assoc]; rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; rw [show t * (-x / 2) = -(t * (x / 2)) by ring, Real.sin_neg, neg_sq]
  have hsin_prod_sign : (∀ t, Real.sin (t * (a0 / 2)) * Real.sin (t * (b0 / 2)) * Real.sin (t * c0) = Real.sin (t * a / 2) * Real.sin (t * b / 2) * Real.sin (t * c)) ∨ (∀ t, Real.sin (t * (a0 / 2)) * Real.sin (t * (b0 / 2)) * Real.sin (t * c0) = -(Real.sin (t * a / 2) * Real.sin (t * b / 2) * Real.sin (t * c))) := by
    have hs : ∀ x : ℝ, (∀ t, Real.sin (t * (x / 2)) = Real.sin (t * |x| / 2)) ∨ (∀ t, Real.sin (t * (x / 2)) = -Real.sin (t * |x| / 2)) := fun x => by
      rcases le_or_gt 0 x with h | h
      · left; intro t; rw [abs_of_nonneg h, mul_div_assoc]
      · right; intro t; rw [abs_of_neg h, show t * -x / 2 = -(t * (x / 2)) by ring, Real.sin_neg, neg_neg]
    have hs1 : (∀ t, Real.sin (t * c0) = Real.sin (t * c)) ∨ (∀ t, Real.sin (t * c0) = -Real.sin (t * c)) := by
      rcases le_or_gt 0 c0 with h | h
      · left; intro t; dsimp [c]; rw [abs_of_nonneg h]
      · right; intro t; dsimp [c]; rw [abs_of_neg h, show t * -c0 = -(t * c0) by ring, Real.sin_neg, neg_neg]
    rcases hs a0 with ha' | ha' <;> rcases hs b0 with hb' | hb' <;> rcases hs1 with hc' | hc'
    · left; intro t; rw [ha' t, hb' t, hc' t]
    · right; intro t; rw [ha' t, hb' t, hc' t]; ring
    · right; intro t; rw [ha' t, hb' t, hc' t]; ring
    · left; intro t; rw [ha' t, hb' t, hc' t]; ring
    · right; intro t; rw [ha' t, hb' t, hc' t]; ring
    · left; intro t; rw [ha' t, hb' t, hc' t]; ring
    · left; intro t; rw [ha' t, hb' t, hc' t]; ring
    · right; intro t; rw [ha' t, hb' t, hc' t]; ring
  refine ⟨fun s => by rw [(zmod4_norm_sq_formulas φ s).1]; dsimp [a, b, c]; unfold z4p0; rw [hcos_abs, hcos_abs, hcos_abs1], fun s => by rw [(zmod4_norm_sq_formulas φ s).2.1]; dsimp [a, b, c]; unfold z4p2; rw [hcos_abs, hcos_abs, hcos_abs1], ?_⟩
  rcases hsin_prod_sign with hp | hm
  · left; intro s; refine ⟨?_, ?_⟩
    · rw [(zmod4_norm_sq_formulas φ s).2.2.1]; unfold z4p1; rw [← hsin_sq_abs s a0, ← hsin_sq_abs s b0]; rw [show 2 * Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0) = 2 * (Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0)) by ring, hp s]; ring
    · rw [(zmod4_norm_sq_formulas φ s).2.2.2]; unfold z4p3; rw [← hsin_sq_abs s a0, ← hsin_sq_abs s b0]; rw [show 2 * Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0) = 2 * (Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0)) by ring, hp s]; ring
  · right; intro s; refine ⟨?_, ?_⟩
    · rw [(zmod4_norm_sq_formulas φ s).2.2.2]; unfold z4p1; rw [← hsin_sq_abs s a0, ← hsin_sq_abs s b0]; rw [show 2 * Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0) = 2 * (Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0)) by ring, hm s]; ring
    · rw [(zmod4_norm_sq_formulas φ s).2.2.1]; unfold z4p3; rw [← hsin_sq_abs s a0, ← hsin_sq_abs s b0]; rw [show 2 * Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0) = 2 * (Real.sin (s * (a0 / 2)) * Real.sin (s * (b0 / 2)) * Real.sin (s * c0)) by ring, hm s]; ring
private theorem thm1_zmod4_flow (φ : ZMod 4 → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : deriv (fun s : ℝ => entG (expI ∘ (s • φ))) 1 ≤ 2 * entG (expI ∘ φ) := by
  have heq : ∀ s : ℝ, entG (expI ∘ (s • φ)) = ∑ k : Fin 4, negMulLog (‖fG (fun x => expI (s * φ x)) (zmod4Char k)‖ ^ 2) := fun s => (by unfold entG; exact (Equiv.sum_comp zmod4CharEquiv _).symm); let a0 := φ 2 - φ 0; let b0 := φ 3 - φ 1; let c0 := (φ 1 + φ 3 - φ 0 - φ 2) / 2; let a := |a0|; let b := |b0|; let c := |c0|
  have ha0 : 0 ≤ a := abs_nonneg _; have hb0 : 0 ≤ b := abs_nonneg _; have hc0 : 0 ≤ c := abs_nonneg _; have hsim : (a + b) / 2 + c ≤ π := by
    have h0 := hφ 0; have h1 := hφ 1; have h2 := hφ 2; have h3 := hφ 3
    have ha_m0 : a / 2 ≤ (φ 0 + φ 2) / 2 ∧ (φ 0 + φ 2) / 2 ≤ π - a / 2 := by dsimp [a, a0]; constructor <;> rcases le_or_gt 0 (φ 2 - φ 0) with h | h <;> (first | rw [abs_of_nonneg h] | rw [abs_of_neg h]) <;> linarith
    have hb_m1 : b / 2 ≤ (φ 1 + φ 3) / 2 ∧ (φ 1 + φ 3) / 2 ≤ π - b / 2 := by dsimp [b, b0]; constructor <;> rcases le_or_gt 0 (φ 3 - φ 1) with h | h <;> (first | rw [abs_of_nonneg h] | rw [abs_of_neg h]) <;> linarith
    have hc_le : c ≤ π - (a + b) / 2 := abs_le.mpr ⟨by dsimp [c0]; linarith, by dsimp [c0]; linarith⟩; linarith
  obtain ⟨hq0_eq, hq2_eq, hq13_eq⟩ := zmod4_q_eq_norm_sq φ; let q0 (t : ℝ) := z4p0 (t * a) (t * b) (t * c); let q2 (t : ℝ) := z4p2 (t * a) (t * b) (t * c); let q1 (t : ℝ) := z4p1 (t * a) (t * b) (t * c); let q3 (t : ℝ) := z4p3 (t * a) (t * b) (t * c); have hfn_eq : (fun s : ℝ => entG (expI ∘ (s • φ))) = fun s => negMulLog (q0 s) + negMulLog (q2 s) + negMulLog (q1 s) + negMulLog (q3 s) := funext fun s => by
    rw [heq s, Fin.sum_univ_four, ← hq0_eq s, ← hq2_eq s]
    rcases hq13_eq with hp | hm
    · rw [← (hp s).1, ← (hp s).2]; ring
    · rw [← (hm s).1, ← (hm s).2]; ring
  have hq1_sq : q1 1 = 0 → ∃ C, ∀ᶠ h in nhds (0 : ℝ), q1 (1 + h) ≤ C * |h| ^ 2 := hq13_eq.elim (fun hp => zmod4_sq_bound φ 1 q1 fun t => (hp t).1) (fun hm => zmod4_sq_bound φ 3 q1 fun t => (hm t).1); have hq3_sq : q3 1 = 0 → ∃ C, ∀ᶠ h in nhds (0 : ℝ), q3 (1 + h) ≤ C * |h| ^ 2 := hq13_eq.elim (fun hp => zmod4_sq_bound φ 3 q3 fun t => (hp t).2) (fun hm => zmod4_sq_bound φ 1 q3 fun t => (hm t).2)
  have hdl0 := hasDerivAt_negMulLog_of_sq_bound (fun t => z4p0_nonneg _ _ _) (hasDerivAt_z4p0 a b c) (zmod4_sq_bound φ 0 q0 hq0_eq); have hdl2 := hasDerivAt_negMulLog_of_sq_bound (fun t => z4p2_nonneg _ _ _) (hasDerivAt_z4p2 a b c) (zmod4_sq_bound φ 2 q2 hq2_eq); have hdl1 := hasDerivAt_negMulLog_of_sq_bound (fun t => z4p1_nonneg _ _ _) (hasDerivAt_z4p1 a b c) hq1_sq; have hdl3 := hasDerivAt_negMulLog_of_sq_bound (fun t => z4p3_nonneg _ _ _) (hasDerivAt_z4p3 a b c) hq3_sq
  have hd_tot := ((hdl0.fun_add hdl2).fun_add hdl1).fun_add hdl3; rw [hfn_eq]; dsimp only [q0, q2, q1, q3]; rw [hd_tot.deriv]; have hsum_d : z4d0 a b c + z4d2 a b c + z4d1 a b c + z4d3 a b c = 0 := (by unfold z4d0 z4d2 z4d1 z4d3; ring); have hp0_fl : 0 ≤ 2 * z4p0 a b c - z4d0 a b c := zmod4_p0_cos_flow φ hφ; have ha_pi : a ≤ π := abs_le.mpr ⟨by dsimp [a0]; linarith [(hφ 0).1, (hφ 0).2, (hφ 2).1, (hφ 2).2], by dsimp [a0]; linarith [(hφ 0).1, (hφ 0).2, (hφ 2).1, (hφ 2).2]⟩
  have hb_pi : b ≤ π := abs_le.mpr ⟨by dsimp [b0]; linarith [(hφ 1).1, (hφ 1).2, (hφ 3).1, (hφ 3).2], by dsimp [b0]; linarith [(hφ 1).1, (hφ 1).2, (hφ 3).1, (hφ 3).2]⟩; have hcore := zmod4_flow_core ha0 hb0 hc0 ha_pi hb_pi hsim hp0_fl; have hent1 : entG (expI ∘ φ) = negMulLog (z4p0 a b c) + negMulLog (z4p2 a b c) + negMulLog (z4p1 a b c) + negMulLog (z4p3 a b c) := by have h1 := congrFun hfn_eq 1; dsimp [q0, q2, q1, q3] at h1; simpa only [one_smul, one_mul] using h1
  rw [hent1]; simp only [one_mul]; unfold negMulLog; linarith only [hcore, hsum_d]
/-! #### Part 1C: Arbitrary-Weight `Ω_2` Spectral-Mixture Closure & All 2-Bit Marginals (`P69-2D`) -/
private noncomputable def fCube {n : ℕ} (s : ℝ) (φ : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ‖((2 : ℂ)⁻¹ ^ n) * ∑ x : Fin n → Bool, expI (s * φ x) * ↑(chi S x)‖ ^ 2
private lemma omega2_sin_deriv_bound {u v w σ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π) (hv0 : 0 ≤ v) (hv1 : v ≤ π) (hw_pi : |w| ≤ π) (hσ : σ = 1 ∨ σ = -1) : (u / 2 * Real.sin (u / 2) * Real.cos (u / 2) + v / 2 * Real.sin (v / 2) * Real.cos (v / 2) - σ * (u / 2 * Real.cos (u / 2) * Real.sin (v / 2) * Real.cos w + v / 2 * Real.sin (u / 2) * Real.cos (v / 2) * Real.cos w - w * Real.sin (u / 2) * Real.sin (v / 2) * Real.sin w)) / 2 ≤ Real.sin (u / 2) ^ 2 + Real.sin (v / 2) ^ 2 - 2 * σ * Real.sin (u / 2) * Real.sin (v / 2) * Real.cos w := by
  have hsu : 0 ≤ Real.sin (u / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have hsv : 0 ≤ Real.sin (v / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]); have h1u : u / 2 * Real.cos (u / 2) ≤ Real.sin (u / 2) := mul_cos_le_sin (by linarith) (by linarith); have h1v : v / 2 * Real.cos (v / 2) ≤ Real.sin (v / 2) := mul_cos_le_sin (by linarith) (by linarith); set x := (u + v) / 4; set y := (u - v) / 4
  have hxy1 : x + y = u / 2 := (by dsimp [x, y]; ring); have hxy2 : x - y = v / 2 := (by dsimp [x, y]; ring); have hdiff : Real.sin (u / 2) - Real.sin (v / 2) = 2 * Real.cos x * Real.sin y := by have h1 := Real.sin_add x y; have h2 := Real.sin_sub x y; rw [hxy1] at h1; rw [hxy2] at h2; linarith only [h1, h2]
  have hderiv : u / 2 * Real.cos (u / 2) - v / 2 * Real.cos (v / 2) = 2 * (y * Real.cos x * Real.cos y - x * Real.sin x * Real.sin y) := (by have h1 := Real.cos_add x y; have h2 := Real.cos_sub x y; rw [hxy1] at h1; rw [hxy2] at h2; dsimp [x, y] at h1 h2 ⊢; linear_combination (u / 2) * h1 - (v / 2) * h2); have hA : 2 * (Real.sin (u / 2) - Real.sin (v / 2)) * (u / 2 * Real.cos (u / 2) - v / 2 * Real.cos (v / 2)) ≤ 2 * (Real.sin (u / 2) - Real.sin (v / 2)) ^ 2 := by
    rw [hdiff, hderiv]; have hx0 : 0 ≤ x := (by dsimp [x]; linarith); have hcx : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by dsimp [x]; linarith [Real.pi_pos], by dsimp [x]; linarith⟩; have hsx : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by dsimp [x]; linarith [Real.pi_pos]); have h1 := sin_mul_cos_le_sq (w := y) (abs_le.mpr ⟨by dsimp [y]; linarith [Real.pi_pos], by dsimp [y]; linarith [Real.pi_pos]⟩)
    have h2 : 0 ≤ x * Real.cos x * Real.sin x * Real.sin y ^ 2 := mul_nonneg (mul_nonneg (mul_nonneg hx0 hcx) hsx) (sq_nonneg _); nlinarith only [h1, h2, sq_nonneg (Real.cos x)]
  have hcw := Real.cos_two_mul (w / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hcw; have hsw := Real.sin_two_mul (w / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hsw; have hsqw := Real.sin_sq_add_cos_sq (w / 2)
  rcases hσ with rfl | rfl
  · have hB : 4 * ((u / 2 * Real.cos (u / 2) * Real.sin (v / 2) + v / 2 * Real.sin (u / 2) * Real.cos (v / 2)) * Real.sin (w / 2) ^ 2 + Real.sin (u / 2) * Real.sin (v / 2) * (w * Real.sin (w / 2) * Real.cos (w / 2))) ≤ 4 * (4 * Real.sin (u / 2) * Real.sin (v / 2) * Real.sin (w / 2) ^ 2) := by
      have hw2 := sin_mul_cos_le_sq (w := w / 2) (abs_le.mpr ⟨by linarith [(abs_le.mp hw_pi).1], by linarith [(abs_le.mp hw_pi).2]⟩); nlinarith only [hw2, mul_le_mul_of_nonneg_right h1u hsv, mul_le_mul_of_nonneg_left h1v hsu, sq_nonneg (Real.sin (w / 2)), mul_nonneg hsu hsv]
    have h4eq : 2 * (u / 2 * Real.sin (u / 2) * Real.cos (u / 2) + v / 2 * Real.sin (v / 2) * Real.cos (v / 2) - (u / 2 * Real.cos (u / 2) * Real.sin (v / 2) * Real.cos w + v / 2 * Real.sin (u / 2) * Real.cos (v / 2) * Real.cos w - w * Real.sin (u / 2) * Real.sin (v / 2) * Real.sin w)) = 2 * (Real.sin (u / 2) - Real.sin (v / 2)) * (u / 2 * Real.cos (u / 2) - v / 2 * Real.cos (v / 2)) +
        4 * ((u / 2 * Real.cos (u / 2) * Real.sin (v / 2) + v / 2 * Real.sin (u / 2) * Real.cos (v / 2)) * Real.sin (w / 2) ^ 2 + Real.sin (u / 2) * Real.sin (v / 2) * (w * Real.sin (w / 2) * Real.cos (w / 2))) := by
      linear_combination -(u * Real.cos (u / 2) * Real.sin (v / 2) + v * Real.sin (u / 2) * Real.cos (v / 2)) * (hcw + 2 * hsqw) + 2 * w * Real.sin (u / 2) * Real.sin (v / 2) * hsw
    have h4rhs : 4 * (Real.sin (u / 2) ^ 2 + Real.sin (v / 2) ^ 2 - 2 * 1 * Real.sin (u / 2) * Real.sin (v / 2) * Real.cos w) = 4 * (Real.sin (u / 2) - Real.sin (v / 2)) ^ 2 + 4 * (4 * Real.sin (u / 2) * Real.sin (v / 2) * Real.sin (w / 2) ^ 2) := (by linear_combination -(8 * Real.sin (u / 2) * Real.sin (v / 2)) * (hcw + 2 * hsqw)); linarith only [hA, hB, h4eq, h4rhs, sq_nonneg (Real.sin (u / 2) - Real.sin (v / 2))]
  · have hB : 4 * ((u / 2 * Real.cos (u / 2) * Real.sin (v / 2) + v / 2 * Real.sin (u / 2) * Real.cos (v / 2)) * Real.cos (w / 2) ^ 2 - Real.sin (u / 2) * Real.sin (v / 2) * (w * Real.sin (w / 2) * Real.cos (w / 2))) ≤ 2 * (4 * Real.sin (u / 2) * Real.sin (v / 2) * Real.cos (w / 2) ^ 2) := by
      have hw_nn : 0 ≤ w * Real.sin (w / 2) * Real.cos (w / 2) := by
        rcases le_or_gt 0 w with hw0 | hw0
        · have h1 : w / 2 ≤ π / 2 := (by linarith [(abs_le.mp hw_pi).2]); exact mul_nonneg (mul_nonneg hw0 (Real.sin_nonneg_of_nonneg_of_le_pi (x := w / 2) (by linarith) (by linarith [Real.pi_pos]))) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩)
        · have h1 : (-w) / 2 ≤ π / 2 := (by linarith [(abs_le.mp hw_pi).1]); have h2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ -w) (Real.sin_nonneg_of_nonneg_of_le_pi (x := (-w) / 2) (by linarith) (by linarith [Real.pi_pos]))) (Real.cos_nonneg_of_mem_Icc (x := (-w) / 2) ⟨by linarith [Real.pi_pos], h1⟩); rw [neg_div, Real.sin_neg, Real.cos_neg] at h2; linarith only [h2]
      nlinarith only [hw_nn, mul_le_mul_of_nonneg_right h1u hsv, mul_le_mul_of_nonneg_left h1v hsu, sq_nonneg (Real.cos (w / 2)), mul_nonneg hsu hsv]
    have h4eq : 2 * (u / 2 * Real.sin (u / 2) * Real.cos (u / 2) + v / 2 * Real.sin (v / 2) * Real.cos (v / 2) - (-1) * (u / 2 * Real.cos (u / 2) * Real.sin (v / 2) * Real.cos w + v / 2 * Real.sin (u / 2) * Real.cos (v / 2) * Real.cos w - w * Real.sin (u / 2) * Real.sin (v / 2) * Real.sin w)) = 2 * (Real.sin (u / 2) - Real.sin (v / 2)) * (u / 2 * Real.cos (u / 2) - v / 2 * Real.cos (v / 2)) +
        4 * ((u / 2 * Real.cos (u / 2) * Real.sin (v / 2) + v / 2 * Real.sin (u / 2) * Real.cos (v / 2)) * Real.cos (w / 2) ^ 2 - Real.sin (u / 2) * Real.sin (v / 2) * (w * Real.sin (w / 2) * Real.cos (w / 2))) := by
      linear_combination (u * Real.cos (u / 2) * Real.sin (v / 2) + v * Real.sin (u / 2) * Real.cos (v / 2)) * hcw - 2 * w * Real.sin (u / 2) * Real.sin (v / 2) * hsw
    have h4rhs : 4 * (Real.sin (u / 2) ^ 2 + Real.sin (v / 2) ^ 2 - 2 * (-1) * Real.sin (u / 2) * Real.sin (v / 2) * Real.cos w) = 4 * (Real.sin (u / 2) - Real.sin (v / 2)) ^ 2 + 4 * (4 * Real.sin (u / 2) * Real.sin (v / 2) * Real.cos (w / 2) ^ 2) := (by linear_combination (8 * Real.sin (u / 2) * Real.sin (v / 2)) * hcw); have hpos_c : 0 ≤ 4 * Real.sin (u / 2) * Real.sin (v / 2) * Real.cos (w / 2) ^ 2 := by positivity
    linarith only [hA, hB, h4eq, h4rhs, hpos_c, sq_nonneg (Real.sin (u / 2) - Real.sin (v / 2))]
private lemma omega2_pair_D {f g : ℝ → ℝ} {df dg z0 z1 z2 z3 : ℝ} (hz0 : 0 ≤ z0) (hz0' : z0 ≤ π) (hz1 : 0 ≤ z1) (hz1' : z1 ≤ π) (hz2 : 0 ≤ z2) (hz2' : z2 ≤ π) (hz3 : 0 ≤ z3) (hz3' : z3 ≤ π) (hdf : HasDerivAt f df 1) (hdg : HasDerivAt g dg 1) (hsum : ∀ s, f s + g s = (Real.sin (s * ((z2 - z0) / 2)) ^ 2 + Real.sin (s * ((z3 - z1) / 2)) ^ 2) / 2) : 0 ≤ (2 * f 1 - df) + (2 * g 1 - dg) := by
  set a := z2 - z0; set b := z3 - z1; have hd_uv : HasDerivAt (fun s => f s + g s) (df + dg) 1 := hdf.add hdg; have hd_sin : HasDerivAt (fun s => f s + g s) (a / 2 * Real.sin (a / 2) * Real.cos (a / 2) + b / 2 * Real.sin (b / 2) * Real.cos (b / 2)) 1 := by
    rw [show (fun s => f s + g s) = fun s => (Real.sin (s * (a / 2)) ^ 2 + Real.sin (s * (b / 2)) ^ 2) / 2 from funext hsum]; exact ((((hd_sin_mul 1 (a / 2)).pow 2).add ((hd_sin_mul 1 (b / 2)).pow 2)).div_const 2).congr_deriv (by simp only [one_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
  have heq_d := hd_uv.unique hd_sin; have h1 := hsum 1; simp only [one_mul] at h1; have hD_eq : 2 * (f 1 + g 1) - (df + dg) = (Dfn |a| + Dfn |b|) / 2 := by
    rw [h1, heq_d]; have heva : Dfn |a| = Dfn a := (le_or_gt 0 a).elim (fun h => by rw [abs_of_nonneg h]) (fun h => by rw [abs_of_neg h, Dfn_even]); have hevb : Dfn |b| = Dfn b := (le_or_gt 0 b).elim (fun h => by rw [abs_of_nonneg h]) (fun h => by rw [abs_of_neg h, Dfn_even]); rw [heva, hevb]; unfold Dfn; have hca := Real.cos_two_mul (a / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hca; have hcb := Real.cos_two_mul (b / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hcb
    have hsa := Real.sin_two_mul (a / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hsa; have hsb := Real.sin_two_mul (b / 2); rw [mul_div_cancel₀ _ (by norm_num)] at hsb; linear_combination (1 / 2) * (hca + 2 * Real.sin_sq_add_cos_sq (a / 2)) + (a / 4) * hsa + (1 / 2) * (hcb + 2 * Real.sin_sq_add_cos_sq (b / 2)) + (b / 4) * hsb
  have hDa : 0 ≤ Dfn |a| := Dfn_nonneg (abs_nonneg _) (abs_le.mpr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩); have hDb : 0 ≤ Dfn |b| := Dfn_nonneg (abs_nonneg _) (abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩); linarith
private lemma omega2_formula4 (z0 z1 z2 z3 t : ℝ) : let a := z2 - z0; let b := z3 - z1; let c := (z1 + z3 - z0 - z2) / 2
    ‖(2 : ℂ)⁻¹ ^ 2 * (expI (t * z0) + expI (t * z2) + expI (t * z1) + expI (t * z3))‖ ^ 2 = (Real.cos (t * (a / 2)) ^ 2 + Real.cos (t * (b / 2)) ^ 2 + 2 * Real.cos (t * (a / 2)) * Real.cos (t * (b / 2)) * Real.cos (t * c)) / 4 ∧
    ‖(2 : ℂ)⁻¹ ^ 2 * (expI (t * z0) + expI (t * z2) - expI (t * z1) - expI (t * z3))‖ ^ 2 = (Real.cos (t * (a / 2)) ^ 2 + Real.cos (t * (b / 2)) ^ 2 - 2 * Real.cos (t * (a / 2)) * Real.cos (t * (b / 2)) * Real.cos (t * c)) / 4 ∧
    ‖(2 : ℂ)⁻¹ ^ 2 * (expI (t * z0) - expI (t * z2) + expI (t * z1) - expI (t * z3))‖ ^ 2 = (Real.sin (t * (a / 2)) ^ 2 + Real.sin (t * (b / 2)) ^ 2 + 2 * Real.sin (t * (a / 2)) * Real.sin (t * (b / 2)) * Real.cos (t * c)) / 4 ∧
    ‖(2 : ℂ)⁻¹ ^ 2 * (expI (t * z0) - expI (t * z2) - expI (t * z1) + expI (t * z3))‖ ^ 2 = (Real.sin (t * (a / 2)) ^ 2 + Real.sin (t * (b / 2)) ^ 2 - 2 * Real.sin (t * (a / 2)) * Real.sin (t * (b / 2)) * Real.cos (t * c)) / 4 := by
  intro a b c; have hnsq : ∀ z : ℂ, ‖(2 : ℂ)⁻¹ ^ 2 * z‖ ^ 2 = (z.re ^ 2 + z.im ^ 2) / 16 := fun z => (by rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring); have hexp_re : ∀ θ : ℝ, (expI θ).re = Real.cos θ := expI_re; have hexp_im : ∀ θ : ℝ, (expI θ).im = Real.sin θ := fun θ => by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  set p0 := t * z0; set p1 := t * z1; set p2 := t * z2; set p3 := t * z3; set m0 := (p0 + p2) / 2; set m1 := (p1 + p3) / 2; set α := t * (a / 2); set β := t * (b / 2); set γ := t * c; have hp0 : p0 = m0 - α := (by dsimp [m0, α, a, p0, p2]; ring); have hp2 : p2 = m0 + α := (by dsimp [m0, α, a, p0, p2]; ring); have hp1 : p1 = m1 - β := (by dsimp [m1, β, b, p1, p3]; ring); have hp3 : p3 = m1 + β := by dsimp [m1, β, b, p1, p3]; ring
  have hm10 : m1 - m0 = γ := (by dsimp [m0, m1, γ, c, p0, p1, p2, p3]; ring); have hadd_cos : ∀ m x : ℝ, Real.cos (m - x) + Real.cos (m + x) = 2 * Real.cos m * Real.cos x := fun m x => (by rw [Real.cos_sub, Real.cos_add]; ring); have hadd_sin : ∀ m x : ℝ, Real.sin (m - x) + Real.sin (m + x) = 2 * Real.sin m * Real.cos x := fun m x => by rw [Real.sin_sub, Real.sin_add]; ring
  have hsub_cos : ∀ m x : ℝ, Real.cos (m - x) - Real.cos (m + x) = 2 * Real.sin m * Real.sin x := fun m x => (by rw [Real.cos_sub, Real.cos_add]; ring); have hsub_sin : ∀ m x : ℝ, Real.sin (m - x) - Real.sin (m + x) = -2 * Real.cos m * Real.sin x := fun m x => by rw [Real.sin_sub, Real.sin_add]; ring
  have hev : ∀ s : ℝ, ((Real.cos p0 + Real.cos p2 + s * (Real.cos p1 + Real.cos p3)) ^ 2 + (Real.sin p0 + Real.sin p2 + s * (Real.sin p1 + Real.sin p3)) ^ 2) / 16 = (Real.cos α ^ 2 + s ^ 2 * Real.cos β ^ 2 + 2 * s * Real.cos α * Real.cos β * Real.cos γ) / 4 := fun s => by
    rw [hp0, hp2, hp1, hp3, hadd_cos m0 α, hadd_cos m1 β, hadd_sin m0 α, hadd_sin m1 β]; have hsq0 := Real.sin_sq_add_cos_sq m0; have hsq1 := Real.sin_sq_add_cos_sq m1; have hcd := Real.cos_sub m1 m0; rw [hm10] at hcd; linear_combination (Real.cos α ^ 2 / 4) * hsq0 + (s ^ 2 * Real.cos β ^ 2 / 4) * hsq1 - (s * Real.cos α * Real.cos β / 2) * hcd
  have hodd : ∀ s : ℝ, ((Real.cos p0 - Real.cos p2 + s * (Real.cos p1 - Real.cos p3)) ^ 2 + (Real.sin p0 - Real.sin p2 + s * (Real.sin p1 - Real.sin p3)) ^ 2) / 16 = (Real.sin α ^ 2 + s ^ 2 * Real.sin β ^ 2 + 2 * s * Real.sin α * Real.sin β * Real.cos γ) / 4 := fun s => by
    rw [hp0, hp2, hp1, hp3, hsub_cos m0 α, hsub_cos m1 β, hsub_sin m0 α, hsub_sin m1 β]; have hsq0 := Real.sin_sq_add_cos_sq m0; have hsq1 := Real.sin_sq_add_cos_sq m1; have hcd := Real.cos_sub m1 m0; rw [hm10] at hcd; linear_combination (Real.sin α ^ 2 / 4) * hsq0 + (s ^ 2 * Real.sin β ^ 2 / 4) * hsq1 - (s * Real.sin α * Real.sin β / 2) * hcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnsq]; simp only [Complex.add_re, Complex.add_im, hexp_re, hexp_im]; have := hev 1; convert this using 2 <;> ring
  · rw [hnsq]; simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, hexp_re, hexp_im]; have := hev (-1); convert this using 2 <;> ring
  · rw [hnsq]; simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, hexp_re, hexp_im]; have := hodd 1; convert this using 2 <;> ring
  · rw [hnsq]; simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, hexp_re, hexp_im]; have := hodd (-1); convert this using 2 <;> ring
private lemma omega2_diff_single {z0 z1 z2 z3 : ℝ} (hz0 : 0 ≤ z0) (hz0' : z0 ≤ π) (hz1 : 0 ≤ z1) (hz1' : z1 ≤ π) (hz2 : 0 ≤ z2) (hz2' : z2 ≤ π) (hz3 : 0 ≤ z3) (hz3' : z3 ≤ π) : let a := z2 - z0; let b := z3 - z1; let c := (z1 + z3 - z0 - z2) / 2
    let p (t : ℝ) := (Real.sin (t * (a / 2)) ^ 2 + Real.sin (t * (b / 2)) ^ 2 - 2 * Real.sin (t * (a / 2)) * Real.sin (t * (b / 2)) * Real.cos (t * c)) / 4; ∃ dp, HasDerivAt p dp 1 ∧ dp ≤ 4 * p 1 := by
  intro a b c p; let dp := (a / 2 * Real.sin (a / 2) * Real.cos (a / 2) + b / 2 * Real.sin (b / 2) * Real.cos (b / 2) - a / 2 * Real.cos (a / 2) * Real.sin (b / 2) * Real.cos c - b / 2 * Real.sin (a / 2) * Real.cos (b / 2) * Real.cos c + c * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin c) / 2
  refine ⟨dp, (((((hd_sin_mul 1 (a / 2)).pow 2).fun_add ((hd_sin_mul 1 (b / 2)).pow 2)).fun_sub (((((hd_sin_mul 1 (a / 2)).const_mul 2).fun_mul (hd_sin_mul 1 (b / 2))).fun_mul (hd_cos_mul 1 c)))).div_const 4).congr_deriv (by dsimp [dp]; simp only [one_mul, pow_one]; ring), ?_⟩
  have ha_le : |a| ≤ π := abs_le.mpr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩; have hb_le : |b| ≤ π := abs_le.mpr ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩; have hc_le : |c| ≤ π := abs_le.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · have := omega2_sin_deriv_bound (u := a) (v := b) (w := c) (σ := 1) ha0 (by rwa [abs_of_nonneg ha0] at ha_le) hb0 (by rwa [abs_of_nonneg hb0] at hb_le) hc_le (Or.inl rfl); dsimp [dp, p]; simp only [one_mul]; linarith
  · have := omega2_sin_deriv_bound (u := a) (v := -b) (w := c) (σ := -1) ha0 (by rwa [abs_of_nonneg ha0] at ha_le) (by linarith) (by rw [abs_of_neg hb0] at hb_le; exact hb_le) hc_le (Or.inr rfl); simp only [neg_div, Real.sin_neg, Real.cos_neg] at this; dsimp [dp, p]; simp only [one_mul]; linarith
  · have := omega2_sin_deriv_bound (u := -a) (v := b) (w := c) (σ := -1) (by linarith) (by rw [abs_of_neg ha0] at ha_le; exact ha_le) hb0 (by rwa [abs_of_nonneg hb0] at hb_le) hc_le (Or.inr rfl); simp only [neg_div, Real.sin_neg, Real.cos_neg] at this; dsimp [dp, p]; simp only [one_mul]; linarith
  · have := omega2_sin_deriv_bound (u := -a) (v := -b) (w := c) (σ := 1) (by linarith) (by rw [abs_of_neg ha0] at ha_le; exact ha_le) (by linarith) (by rw [abs_of_neg hb0] at hb_le; exact hb_le) hc_le (Or.inl rfl); simp only [neg_div, Real.sin_neg, Real.cos_neg] at this; dsimp [dp, p]; simp only [one_mul]; linarith
private lemma omega2_p0_cos_flow (φ : (Fin 2 → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : ∃ d0, HasDerivAt (fun s => fCube s φ ∅) d0 1 ∧ 0 ≤ 2 * fCube 1 φ ∅ - d0 := by
  have hp0_cos : ∀ s : ℝ, fCube s φ ∅ = (1 / 16 : ℝ) * ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool, Real.cos (s * (φ x - φ y)) := fun s => by
    have hC : ((fCube s φ ∅ : ℝ) : ℂ) = ((1 / 16 : ℝ) : ℂ) * ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool, expI (s * (φ x - φ y)) := by
      unfold fCube; rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; simp only [chi, Finset.prod_empty, Complex.ofReal_one, mul_one, star_mul', star_pow, star_inv₀, star_ofNat, star_sum]
      calc (((2 : ℂ)⁻¹ ^ 2) * ∑ x, expI (s * φ x)) * (((2 : ℂ)⁻¹ ^ 2) * ∑ y, star (expI (s * φ y)))
          = ((1 / 16 : ℝ) : ℂ) * ((∑ x, expI (s * φ x)) * (∑ y, star (expI (s * φ y)))) := by push_cast; ring
        _ = ((1 / 16 : ℝ) : ℂ) * ∑ x, ∑ y, expI (s * (φ x - φ y)) := by congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; rw [← expI_neg, ← expI_add]; congr 1; ring
    have hre := congrArg Complex.re hC; simp only [Complex.ofReal_re] at hre; rw [hre]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun y _ => expI_re _
  let d0 := (1 / 16 : ℝ) * ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool, -((φ x - φ y) * Real.sin (φ x - φ y)); have hd0 : HasDerivAt (fun s => fCube s φ ∅) d0 1 := (by rw [show (fun s => fCube s φ ∅) = fun s => (1 / 16 : ℝ) * ∑ x, ∑ y, Real.cos (s * (φ x - φ y)) from funext hp0_cos]; exact (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (hd_cos_mul 1 (φ x - φ y)).congr_deriv (by rw [one_mul]; ring)).const_mul _); refine ⟨d0, hd0, ?_⟩
  let x00 : Fin 2 → Bool := fun _ => false; let x10 : Fin 2 → Bool := fun i => if i = 0 then true else false; let x01 : Fin 2 → Bool := fun i => if i = 0 then false else true; let x11 : Fin 2 → Bool := fun _ => true; let e : ZMod 4 ≃ (Fin 2 → Bool) :=
    { toFun := fun k => match k with | 0 => x00 | 1 => x10 | 2 => x01 | 3 => x11
      invFun := fun x => if x 0 then (if x 1 then 3 else 1) else (if x 1 then 2 else 0)
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun x => by ext i; fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [x00, x10, x01, x11, h0, h1] }
  have h := thm_p0_flow (ZMod 4) (φ ∘ e) (fun k => hφ (e k)); dsimp only [Function.comp_apply] at h; have hcard : (Fintype.card (ZMod 4) : ℝ)⁻¹ ^ 2 = 1 / 16 := (by norm_num); rw [hcard] at h; have hs1 : ∑ x : ZMod 4, ∑ y : ZMod 4, Real.cos (φ (e x) - φ (e y)) = ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool, Real.cos (φ x - φ y) := by
    have h1 : ∀ x : ZMod 4, ∑ y : ZMod 4, Real.cos (φ (e x) - φ (e y)) = ∑ y : Fin 2 → Bool, Real.cos (φ (e x) - φ y) := fun x => Equiv.sum_comp e (fun y => Real.cos (φ (e x) - φ y)); simp_rw [h1]; exact Equiv.sum_comp e (fun x => ∑ y : Fin 2 → Bool, Real.cos (φ x - φ y))
  have hs2 : ∑ x : ZMod 4, ∑ y : ZMod 4, -((φ (e x) - φ (e y)) * Real.sin (φ (e x) - φ (e y))) = ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool, -((φ x - φ y) * Real.sin (φ x - φ y)) := by
    have h1 : ∀ x : ZMod 4, ∑ y : ZMod 4, -((φ (e x) - φ (e y)) * Real.sin (φ (e x) - φ (e y))) = ∑ y : Fin 2 → Bool, -((φ (e x) - φ y) * Real.sin (φ (e x) - φ y)) := fun x => Equiv.sum_comp e (fun y => -((φ (e x) - φ y) * Real.sin (φ (e x) - φ y))); simp_rw [h1]; exact Equiv.sum_comp e (fun x => ∑ y : Fin 2 → Bool, -((φ x - φ y) * Real.sin (φ x - φ y)))
  rw [hs1, hs2] at h; rw [hp0_cos 1]; simp_rw [one_mul]; dsimp [d0]; linarith
private lemma omega2_hf_eq (φ : (Fin 2 → Bool) → ℝ) (s : ℝ) : let x00 : Fin 2 → Bool := fun _ => false
    let x10 : Fin 2 → Bool := fun i => if i = 0 then true else false; let x01 : Fin 2 → Bool := fun i => if i = 0 then false else true; let x11 : Fin 2 → Bool := fun _ => true; let z0 := φ x00; let z1 := φ x01; let z2 := φ x10; let z3 := φ x11; fCube s φ ∅ = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * z0) + expI (s * z2) + expI (s * z1) + expI (s * z3))‖ ^ 2 ∧
    fCube s φ {1} = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * z0) + expI (s * z2) - expI (s * z1) - expI (s * z3))‖ ^ 2 ∧
    fCube s φ {0} = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * z0) - expI (s * z2) + expI (s * z1) - expI (s * z3))‖ ^ 2 ∧
    fCube s φ {0, 1} = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * z0) - expI (s * z2) - expI (s * z1) + expI (s * z3))‖ ^ 2 := by
  intro x00 x10 x01 x11 z0 z1 z2 z3; have hsum2 : ∀ g : (Fin 2 → Bool) → ℂ, ∑ x : Fin 2 → Bool, g x = g x00 + g x10 + g x01 + g x11 := fun g => by
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 => Bool), Fintype.sum_prod_type, Fintype.sum_bool]; have h1 : ∀ b : Bool, ∑ y : Fin 1 → Bool, g (Fin.consEquiv (fun _ : Fin 2 => Bool) (b, y)) = g (Fin.cons b (fun _ => true)) + g (Fin.cons b (fun _ => false)) := fun b => by rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]; rfl
    simp_rw [h1]; have e00 : Fin.cons false (fun _ : Fin 1 => false) = x00 := by ext i; fin_cases i <;> rfl
    have e01 : Fin.cons false (fun _ : Fin 1 => true) = x01 := by ext i; fin_cases i <;> rfl
    have e10 : Fin.cons true (fun _ : Fin 1 => false) = x10 := by ext i; fin_cases i <;> rfl
    have e11 : Fin.cons true (fun _ : Fin 1 => true) = x11 := by ext i; fin_cases i <;> rfl
    rw [e00, e01, e10, e11]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold fCube; rw [hsum2]; congr 2; simp [chi, x00, x10, x01, x11, sgn, z0, z1, z2, z3]; try ring)
private lemma omega2_pair_ge_aux (φ : (Fin 2 → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) (dp : Finset (Fin 2) → ℝ) (hdp : ∀ U, HasDerivAt (fun s => fCube s φ U) (dp U) 1) {U V : Finset (Fin 2)} (hU : U ≠ ∅) (hV : V ≠ ∅) (hUV : U ≠ V) : 0 ≤ (2 * fCube 1 φ U - dp U) + (2 * fCube 1 φ V - dp V) := by
  let x00 : Fin 2 → Bool := fun _ => false; let x10 : Fin 2 → Bool := fun i => if i = 0 then true else false; let x01 : Fin 2 → Bool := fun i => if i = 0 then false else true; let x11 : Fin 2 → Bool := fun _ => true; have hchi_vals : ∀ W : Finset (Fin 2), W = ∅ ∨ W = {0} ∨ W = {1} ∨ W = {0, 1} := fun W => by
    by_cases h0 : (0 : Fin 2) ∈ W <;> by_cases h1 : (1 : Fin 2) ∈ W
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  have hf_eq := omega2_hf_eq φ; have hformula4 := omega2_formula4; have hcases : (U = {0} ∧ V = {0, 1}) ∨ (U = {0, 1} ∧ V = {0}) ∨ (U = {1} ∧ V = {0, 1}) ∨ (U = {0, 1} ∧ V = {1}) ∨ (U = {0} ∧ V = {1}) ∨ (U = {1} ∧ V = {0}) := by
    rcases hchi_vals U with rfl | rfl | rfl | rfl
    · exact (hU rfl).elim
    · rcases hchi_vals V with rfl | rfl | rfl | rfl
      · exact (hV rfl).elim
      · exact (hUV rfl).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hchi_vals V with rfl | rfl | rfl | rfl
      · exact (hV rfl).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      · exact (hUV rfl).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases hchi_vals V with rfl | rfl | rfl | rfl
      · exact (hV rfl).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact (hUV rfl).elim
  have hsum03 : ∀ s, fCube s φ {0} + fCube s φ {0, 1} = (Real.sin (s * ((φ x10 - φ x00) / 2)) ^ 2 + Real.sin (s * ((φ x11 - φ x01) / 2)) ^ 2) / 2 := fun s => (by rw [(hf_eq s).2.2.1, (hf_eq s).2.2.2, (hformula4 _ _ _ _ s).2.2.1, (hformula4 _ _ _ _ s).2.2.2]; ring); have hsum13 : ∀ s, fCube s φ {1} + fCube s φ {0, 1} = (Real.sin (s * ((φ x01 - φ x00) / 2)) ^ 2 + Real.sin (s * ((φ x11 - φ x10) / 2)) ^ 2) / 2 := fun s => by
    rw [(hf_eq s).2.1, (hf_eq s).2.2.2]; have h1 := (hformula4 (φ x00) (φ x10) (φ x01) (φ x11) s).2.2.1; have h2 := (hformula4 (φ x00) (φ x10) (φ x01) (φ x11) s).2.2.2; have he1 : ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) + expI (s * φ x10) - expI (s * φ x01) - expI (s * φ x11))‖ ^ 2 = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) - expI (s * φ x01) + expI (s * φ x10) - expI (s * φ x11))‖ ^ 2 := by congr 2; ring
    have he2 : ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) - expI (s * φ x10) - expI (s * φ x01) + expI (s * φ x11))‖ ^ 2 = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) - expI (s * φ x01) - expI (s * φ x10) + expI (s * φ x11))‖ ^ 2 := (by congr 2; ring); rw [he1, he2, h1, h2]; ring
  have hsum01 : ∀ s, fCube s φ {0} + fCube s φ {1} = (Real.sin (s * ((φ x11 - φ x00) / 2)) ^ 2 + Real.sin (s * ((φ x01 - φ x10) / 2)) ^ 2) / 2 := fun s => by
    rw [(hf_eq s).2.2.1, (hf_eq s).2.1]; have h1 := (hformula4 (φ x00) (φ x10) (φ x11) (φ x01) s).2.2.1; have h2 := (hformula4 (φ x00) (φ x10) (φ x11) (φ x01) s).2.2.2; have he1 : ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) - expI (s * φ x10) + expI (s * φ x01) - expI (s * φ x11))‖ ^ 2 = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) - expI (s * φ x11) - expI (s * φ x10) + expI (s * φ x01))‖ ^ 2 := by congr 2; ring
    have he2 : ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) + expI (s * φ x10) - expI (s * φ x01) - expI (s * φ x11))‖ ^ 2 = ‖(2 : ℂ)⁻¹ ^ 2 * (expI (s * φ x00) - expI (s * φ x11) + expI (s * φ x10) - expI (s * φ x01))‖ ^ 2 := (by congr 2; ring); rw [he1, he2, h1, h2]; ring
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact omega2_pair_D (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hdp _) (hdp _) hsum03
  · exact omega2_pair_D (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hdp _) (hdp _) fun s => by rw [add_comm]; exact hsum03 s
  · exact omega2_pair_D (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hdp _) (hdp _) hsum13
  · exact omega2_pair_D (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hdp _) (hdp _) fun s => by rw [add_comm]; exact hsum13 s
  · exact omega2_pair_D (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hdp _) (hdp _) hsum01
  · exact omega2_pair_D (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hφ _).1 (hφ _).2 (hdp _) (hdp _) fun s => by rw [add_comm]; exact hsum01 s
private lemma omega2_four_linear (φ : (Fin 2 → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : ∃ (dp : Finset (Fin 2) → ℝ), (∀ U, HasDerivAt (fun s => fCube s φ U) (dp U) 1) ∧ (∀ U, fCube 1 φ U = 0 → ∃ C, ∀ᶠ h in nhds (0 : ℝ), fCube (1 + h) φ U ≤ C * |h| ^ 2) ∧ (∑ U : Finset (Fin 2), fCube 1 φ U = 1) ∧ (∑ U : Finset (Fin 2), dp U = 0) ∧ (0 ≤ 2 * fCube 1 φ ∅ - dp ∅) ∧ (∀ U V : Finset (Fin 2), U ≠ ∅ → V ≠ ∅ → U ≠ V → 0 ≤ (2 * fCube 1 φ U - dp U) + (2 * fCube 1 φ V - dp V)) ∧ (∀ U : Finset (Fin 2), U ≠ ∅ → dp U ≤ 4 * fCube 1 φ U) := by
  let x00 : Fin 2 → Bool := fun _ => false; let x10 : Fin 2 → Bool := fun i => if i = 0 then true else false; let x01 : Fin 2 → Bool := fun i => if i = 0 then false else true; let x11 : Fin 2 → Bool := fun _ => true; have hformula4 := omega2_formula4; have hchi_vals : ∀ U : Finset (Fin 2), U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {0, 1} := fun U => by
    by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  have hf_eq := omega2_hf_eq φ; have hperm_dp : ∀ U : Finset (Fin 2), U ≠ ∅ → ∃ d, HasDerivAt (fun s => fCube s φ U) d 1 ∧ d ≤ 4 * fCube 1 φ U := fun U hU => by
    rcases hchi_vals U with rfl | rfl | rfl | rfl
    · exact (hU rfl).elim
    · obtain ⟨d, hd, hle⟩ := omega2_diff_single (hφ x00).1 (hφ x00).2 (hφ x11).1 (hφ x11).2 (hφ x10).1 (hφ x10).2 (hφ x01).1 (hφ x01).2
      refine ⟨d, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_), ?_⟩
      · dsimp only; rw [(hf_eq s).2.2.1]; have h := (hformula4 (φ x00) (φ x11) (φ x10) (φ x01) s).2.2.2; rw [← h]; congr 2; ring
      · rw [(hf_eq 1).2.2.1]; have h := (hformula4 (φ x00) (φ x11) (φ x10) (φ x01) 1).2.2.2; dsimp only at h hle; rw [← h] at hle; convert hle using 2; congr 2; ring
    · obtain ⟨d, hd, hle⟩ := omega2_diff_single (hφ x00).1 (hφ x00).2 (hφ x01).1 (hφ x01).2 (hφ x11).1 (hφ x11).2 (hφ x10).1 (hφ x10).2
      refine ⟨d, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_), ?_⟩
      · dsimp only; rw [(hf_eq s).2.1]; have h := (hformula4 (φ x00) (φ x01) (φ x11) (φ x10) s).2.2.2; rw [← h]; congr 2; ring
      · rw [(hf_eq 1).2.1]; have h := (hformula4 (φ x00) (φ x01) (φ x11) (φ x10) 1).2.2.2; dsimp only at h hle; rw [← h] at hle; convert hle using 2; congr 2; ring
    · obtain ⟨d, hd, hle⟩ := omega2_diff_single (hφ x00).1 (hφ x00).2 (hφ x01).1 (hφ x01).2 (hφ x10).1 (hφ x10).2 (hφ x11).1 (hφ x11).2
      refine ⟨d, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_), ?_⟩
      · dsimp only; rw [(hf_eq s).2.2.2]; exact (hformula4 (φ x00) (φ x01) (φ x10) (φ x11) s).2.2.2
      · rw [(hf_eq 1).2.2.2]; rw [(hformula4 (φ x00) (φ x01) (φ x10) (φ x11) 1).2.2.2]; exact hle
  obtain ⟨d0, hd0, hp0_ge0⟩ := omega2_p0_cos_flow φ hφ; have hdp_ex : ∀ U : Finset (Fin 2), ∃ d, HasDerivAt (fun s => fCube s φ U) d 1 := fun U => by
    by_cases hU : U = ∅
    · subst hU; exact ⟨d0, hd0⟩
    · obtain ⟨d, hd, _⟩ := hperm_dp U hU; exact ⟨d, hd⟩
  choose dp hdp using hdp_ex; have hsum_one : ∀ s : ℝ, ∑ U : Finset (Fin 2), fCube s φ U = 1 := fun s => by
    have h4 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := (by ext U; simp [hchi_vals U]); rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; obtain ⟨e0, e1, e2, e3⟩ := hf_eq s; obtain ⟨f0, f1, f2, f3⟩ := hformula4 (φ x00) (φ x01) (φ x10) (φ x11) s; rw [e0, e1, e2, e3, f0, f1, f2, f3]
    linarith [Real.sin_sq_add_cos_sq (s * ((φ x10 - φ x00) / 2)), Real.sin_sq_add_cos_sq (s * ((φ x11 - φ x01) / 2))]
  have hsum_dp : ∑ U : Finset (Fin 2), dp U = 0 := by have h1 := HasDerivAt.fun_sum fun U (_ : U ∈ Finset.univ) => hdp U; have h2 : HasDerivAt (fun s : ℝ => ∑ U : Finset (Fin 2), fCube s φ U) 0 1 := (by rw [show (fun s => ∑ U : Finset (Fin 2), fCube s φ U) = fun _ => (1 : ℝ) from funext hsum_one]; exact hasDerivAt_const 1 1); exact h1.unique h2
  have hp0_ge : 0 ≤ 2 * fCube 1 φ ∅ - dp ∅ := (by rwa [(hdp ∅).unique hd0]); refine ⟨dp, hdp, fun U h0 => expI_lincomb_sq_bound ((2 : ℂ)⁻¹ ^ 2) φ (fun x => ↑(chi U x)) h0, hsum_one 1, hsum_dp, hp0_ge, fun U V hU hV hUV => omega2_pair_ge_aux φ hφ dp hdp hU hV hUV, fun U hU => ?_⟩; obtain ⟨d, hd, hle⟩ := hperm_dp U hU; rwa [(hdp U).unique hd]
private lemma omega2_mix_one_neg {q0 q1 q2 q3 b0 b1 b2 b3 : ℝ} (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hsq : q0 + q1 + q2 + q3 = 1) (hsb : b0 + b1 + b2 + b3 = 2) (hb0 : 0 ≤ b0) (hb13 : 0 ≤ b1 + b3) (hb23 : 0 ≤ b2 + b3) (hb3 : b3 < 0) (hlb : -2 * q3 ≤ b3) (hqz0 : q0 = 0 → b0 = 0) (hqz1 : q1 = 0 → b1 = 0) (hqz2 : q2 = 0 → b2 = 0) : (2 - 2 * exp (-1)) * (1 - max (max q0 q1) (max q2 q3)) ≤ b0 * (-log q0) + b1 * (-log q1) + b2 * (-log q2) + b3 * (-log q3) := by
  have hexp_pos : 0 < exp (-1) := exp_pos _; set s := -b3; have hs_pos : 0 < s := (by linarith); have hs_le : s ≤ 2 * q3 := (by linarith); have hq3_pos : 0 < q3 := (by linarith); have hb1_ge : s ≤ b1 := (by linarith); have hb2_ge : s ≤ b2 := (by linarith); have hq1_pos : 0 < q1 := lt_of_le_of_ne hq1 fun h => (by have := hqz1 h.symm; linarith); have hq2_pos : 0 < q2 := lt_of_le_of_ne hq2 fun h => (by have := hqz2 h.symm; linarith); set m := max (max q0 q1) (max q2 q3)
  have hm0 : q0 ≤ m := le_trans (le_max_left _ _) (le_max_left _ _); have hm1 : q1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _); have hm2 : q2 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _); have hm3 : q3 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _); have hm_ge4 : 1 / 4 ≤ m := (by linarith); have hm_pos : 0 < m := by linarith
  have hrew : b0 * (-log q0) + b1 * (-log q1) + b2 * (-log q2) + b3 * (-log q3) = b0 * (-log q0) + (b1 - s) * (-log q1) + (b2 - s) * (-log q2) + s * log (q3 / (q1 * q2)) := (by rw [log_div hq3_pos.ne' (mul_pos hq1_pos hq2_pos).ne', log_mul hq1_pos.ne' hq2_pos.ne']; dsimp [s]; ring); have hbase : (2 - s) * (-log m) + s * log (q3 / (q1 * q2)) ≤ b0 * (-log q0) + b1 * (-log q1) + b2 * (-log q2) + b3 * (-log q3) := by
    rw [hrew]; have h0' : b0 * (-log m) ≤ b0 * (-log q0) := by
      rcases hq0.eq_or_lt with rfl | hqp
      · rw [hqz0 rfl]; simp
      · exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hqp hm0)) hb0
    have h1' : (b1 - s) * (-log m) ≤ (b1 - s) * (-log q1) := mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hq1_pos hm1)) (by linarith); have h2' : (b2 - s) * (-log m) ≤ (b2 - s) * (-log q2) := mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hq2_pos hm2)) (by linarith); have hsum_coef : b0 + (b1 - s) + (b2 - s) = 2 - s := (by dsimp [s]; linarith); linarith [show b0 * (-log m) + (b1 - s) * (-log m) + (b2 - s) * (-log m) = (2 - s) * (-log m) by rw [← hsum_coef]; ring]
  have hlogm_lb : 1 - m ≤ -log m := (by linarith [log_le_sub_one_of_pos hm_pos]); have hmax_cases : m = q3 ∨ m = q1 ∨ m = q2 ∨ m = q0 := by
    dsimp [m]; rcases le_total (max q0 q1) (max q2 q3) with h | h
    · rw [max_eq_right h]; rcases le_total q2 q3 with h' | h'
      · left; exact max_eq_right h'
      · right; right; left; exact max_eq_left h'
    · rw [max_eq_left h]; rcases le_total q0 q1 with h' | h'
      · right; left; exact max_eq_right h'
      · right; right; right; exact max_eq_left h'
  rcases hmax_cases with hmq3 | hmq1 | hmq2 | hmq0
  · have hlog_nn : 0 ≤ log (m ^ 2 / (q1 * q2)) := log_nonneg ((one_le_div (mul_pos hq1_pos hq2_pos)).mpr (by nlinarith only [hm1, hm2, hq1_pos, hq2_pos]))
    have heq : (2 - s) * (-log m) + s * log (q3 / (q1 * q2)) = 2 * (-log m) + s * log (m ^ 2 / (q1 * q2)) := (by rw [← hmq3, log_div hm_pos.ne' (mul_pos hq1_pos hq2_pos).ne', log_div (pow_ne_zero 2 hm_pos.ne') (mul_pos hq1_pos hq2_pos).ne', log_pow]; push_cast; ring); rw [heq] at hbase; have hm_le1 : m ≤ 1 := (by linarith only [hq0, hq1, hq2, hq3, hsq, hmq3]); nlinarith only [hbase, hlogm_lb, mul_nonneg hs_pos.le hlog_nn, mul_nonneg hexp_pos.le (sub_nonneg.mpr hm_le1)]
  · have heq : (2 - s) * (-log m) + s * log (q3 / (q1 * q2)) = 2 * (-log m) - s * log (q2 / q3) := by
      rw [hmq1, log_div hq3_pos.ne' (mul_pos hq1_pos hq2_pos).ne', log_mul hq1_pos.ne' hq2_pos.ne', log_div hq2_pos.ne' hq3_pos.ne']; ring
    rw [heq] at hbase; have hslog : s * log (q2 / q3) ≤ 2 * exp (-1) * (1 - m) := by
      by_cases h23 : q2 ≤ q3
      · have hle0 : log (q2 / q3) ≤ 0 := log_nonpos (div_nonneg hq2_pos.le hq3_pos.le) ((div_le_one hq3_pos).mpr h23); have h1 : s * log (q2 / q3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle0; have hm1' : m ≤ 1 := (by linarith only [hq0, hq1, hq2, hq3, hsq, hmq1]); nlinarith only [h1, mul_nonneg hexp_pos.le (sub_nonneg.mpr hm1')]
      · push Not at h23; have hlog := log_le_div_e (div_pos hq2_pos hq3_pos); have h1 : s * log (q2 / q3) ≤ (2 * q3) * (q2 / q3 / exp 1) := mul_le_mul hs_le hlog (log_nonneg ((one_le_div hq3_pos).mpr h23.le)) (by positivity); have h2 : (2 * q3) * (q2 / q3 / exp 1) = 2 * exp (-1) * q2 := (by rw [exp_neg]; field_simp [hq3_pos.ne', (exp_pos 1).ne']); have hq2_le : q2 ≤ 1 - m := (by linarith only [hq0, hq3, hsq, hmq1]); nlinarith only [h1, h2, hq2_le, hexp_pos]
    linarith only [hbase, hlogm_lb, hslog]
  · have heq : (2 - s) * (-log m) + s * log (q3 / (q1 * q2)) = 2 * (-log m) - s * log (q1 / q3) := by
      rw [hmq2, log_div hq3_pos.ne' (mul_pos hq1_pos hq2_pos).ne', log_mul hq1_pos.ne' hq2_pos.ne', log_div hq1_pos.ne' hq3_pos.ne']; ring
    rw [heq] at hbase; have hslog : s * log (q1 / q3) ≤ 2 * exp (-1) * (1 - m) := by
      by_cases h13 : q1 ≤ q3
      · have hle0 : log (q1 / q3) ≤ 0 := log_nonpos (div_nonneg hq1_pos.le hq3_pos.le) ((div_le_one hq3_pos).mpr h13); have h1 : s * log (q1 / q3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle0; have hm1' : m ≤ 1 := (by linarith only [hq0, hq1, hq2, hq3, hsq, hmq2]); nlinarith only [h1, mul_nonneg hexp_pos.le (sub_nonneg.mpr hm1')]
      · push Not at h13; have hlog := log_le_div_e (div_pos hq1_pos hq3_pos); have h1 : s * log (q1 / q3) ≤ (2 * q3) * (q1 / q3 / exp 1) := mul_le_mul hs_le hlog (log_nonneg ((one_le_div hq3_pos).mpr h13.le)) (by positivity); have h2 : (2 * q3) * (q1 / q3 / exp 1) = 2 * exp (-1) * q1 := (by rw [exp_neg]; field_simp [hq3_pos.ne', (exp_pos 1).ne']); have hq1_le : q1 ≤ 1 - m := (by linarith only [hq0, hq3, hsq, hmq2]); nlinarith only [h1, h2, hq1_le, hexp_pos]
    linarith only [hbase, hlogm_lb, hslog]
  · set v := 1 - m; have hv0 : 0 ≤ v := by linarith
    have hv_le : v ≤ 3 / 4 := (by linarith); have hlog_v : v + v ^ 2 / 2 ≤ -log m := by
      have hmono : MonotoneOn (fun t : ℝ => -log (1 - t) - t - t ^ 2 / 2) (Set.Icc 0 (3 / 4)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 4))
        (((continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun t ht => (by linarith [ht.2] : (0 : ℝ) < 1 - t).ne').neg.sub continuousOn_id).sub ((continuousOn_pow 2).div_const 2))
        (fun t ht => by rw [interior_Icc] at ht; have h1t : 0 < 1 - t := (by linarith [ht.2]); have ha : HasDerivAt (fun x => 1 - x) (-1) t := (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)); exact (((ha.log h1t.ne').neg.fun_sub (hasDerivAt_id' t)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; have h1t : 0 < 1 - t := (by linarith [ht.2]); have ha : HasDerivAt (fun x => 1 - x) (-1) t := (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)); have hd : HasDerivAt (fun x => -log (1 - x) - x - x ^ 2 / 2) (t ^ 2 / (1 - t)) t := (((ha.log h1t.ne').neg.fun_sub (hasDerivAt_id' t)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by field_simp [h1t.ne']; ring)
          rw [hd.deriv]; exact div_nonneg (sq_nonneg _) h1t.le)
      have h := hmono ⟨le_rfl, by norm_num⟩ ⟨hv0, hv_le⟩ hv0; simp only [sub_zero, log_one, neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h; rw [show 1 - v = m by dsimp [v]; ring] at h; linarith
    have heq : (2 - s) * (-log m) + s * log (q3 / (q1 * q2)) = 2 * (-log m) - s * log (q1 * q2 / (m * q3)) := (by rw [log_div hq3_pos.ne' (mul_pos hq1_pos hq2_pos).ne', log_div (mul_pos hq1_pos hq2_pos).ne' (mul_pos hm_pos hq3_pos).ne', log_mul hm_pos.ne' hq3_pos.ne']; ring); rw [heq] at hbase; have hslog : s * log (q1 * q2 / (m * q3)) ≤ v ^ 2 := by
      by_cases hrat : q1 * q2 ≤ m * q3
      · have hle0 : log (q1 * q2 / (m * q3)) ≤ 0 := log_nonpos (div_nonneg (mul_nonneg hq1_pos.le hq2_pos.le) (mul_nonneg hm_pos.le hq3_pos.le)) ((div_le_one (mul_pos hm_pos hq3_pos)).mpr hrat); exact (mul_nonpos_of_nonneg_of_nonpos hs_pos.le hle0).trans (sq_nonneg v)
      · push Not at hrat; have hlog := log_le_div_e (div_pos (mul_pos hq1_pos hq2_pos) (mul_pos hm_pos hq3_pos))
        have h1 : s * log (q1 * q2 / (m * q3)) ≤ (2 * q3) * (q1 * q2 / (m * q3) / exp 1) := mul_le_mul hs_le hlog (log_nonneg ((one_le_div (mul_pos hm_pos hq3_pos)).mpr hrat.le)) (by positivity); have h2 : (2 * q3) * (q1 * q2 / (m * q3) / exp 1) = 2 * q1 * q2 / (m * exp 1) := (by field_simp [hq3_pos.ne', hm_pos.ne', (exp_pos 1).ne']); have h12 : 4 * (q1 * q2) ≤ v ^ 2 := by
          have hq12 : q1 + q2 ≤ v := (by dsimp [v]; linarith only [hq3, hsq, hmq0]); nlinarith only [sq_nonneg (q1 - q2), hq12, hq1_pos, hq2_pos]
        have hme : 1 / 2 ≤ m * exp 1 := (by have h2e : 2 < exp 1 := (by linarith [Real.exp_one_gt_d9]); nlinarith only [hm_ge4, h2e]); have h3 : 2 * q1 * q2 / (m * exp 1) ≤ v ^ 2 := (by rw [div_le_iff₀ (mul_pos hm_pos (exp_pos 1))]; nlinarith only [h12, hme, sq_nonneg v]); linarith only [h1, h2, h3]
    nlinarith only [hbase, hlog_v, hslog, mul_nonneg hexp_pos.le hv0]
private lemma omega2_mix_core {p0 p1 p2 p3 a0 a1 a2 a3 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hsum_p : p0 + p1 + p2 + p3 = 1) (hsum_a : a0 + a1 + a2 + a3 = 2) (ha0 : 0 ≤ a0) (ha12 : 0 ≤ a1 + a2) (ha13 : 0 ≤ a1 + a3) (ha23 : 0 ≤ a2 + a3) (hl1 : -2 * p1 ≤ a1) (hl2 : -2 * p2 ≤ a2) (hl3 : -2 * p3 ≤ a3) (hz0 : p0 = 0 → a0 = 0) (hz1 : p1 = 0 → a1 = 0) (hz2 : p2 = 0 → a2 = 0) (hz3 : p3 = 0 → a3 = 0) : (2 - 2 * exp (-1)) * (1 - max (max p0 p1) (max p2 p3)) ≤ a0 * (-log p0) + a1 * (-log p1) + a2 * (-log p2) + a3 * (-log p3) := by
  set M := max (max p0 p1) (max p2 p3); have hM0 : p0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _); have hM1 : p1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _); have hM2 : p2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _); have hM3 : p3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _); have hM_pos : 0 < M := (by linarith); have hM_le1 : M ≤ 1 := by dsimp [M]; exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  have hlogM_lb : 1 - M ≤ -log M := (by linarith [log_le_sub_one_of_pos hM_pos]); have hterm_ge : ∀ q b : ℝ, 0 ≤ q → q ≤ M → 0 ≤ b → (q = 0 → b = 0) → b * (-log M) ≤ b * (-log q) := fun q b hq hqM hb hz => by
    rcases hq.eq_or_lt with rfl | hqp
    · rw [hz rfl]; simp
    · exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hqp hqM)) hb
  have hexp_pos : 0 < exp (-1) := exp_pos _; by_cases ha1 : a1 < 0
  · have h := omega2_mix_one_neg hp0 hp2 hp3 hp1 (by linarith) (by linarith) ha0 (by linarith) (by linarith) ha1 hl1 hz0 hz2 hz3
    have hm : max (max p0 p2) (max p3 p1) = M := le_antisymm (max_le (max_le hM0 hM2) (max_le hM3 hM1))
      (max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))))
    rw [hm] at h; linarith
  · by_cases ha2 : a2 < 0
    · have h := omega2_mix_one_neg hp0 hp1 hp3 hp2 (by linarith) (by linarith) ha0 ha12 (by linarith) ha2 hl2 hz0 hz1 hz3; have hm : max (max p0 p1) (max p3 p2) = M := (by dsimp [M]; rw [max_comm p3 p2]); rw [hm] at h; linarith
    · by_cases ha3 : a3 < 0
      · exact omega2_mix_one_neg hp0 hp1 hp2 hp3 hsum_p hsum_a ha0 ha13 ha23 ha3 hl3 hz0 hz1 hz2
      · push Not at ha1 ha2 ha3; have h0 := hterm_ge p0 a0 hp0 hM0 ha0 hz0; have h1 := hterm_ge p1 a1 hp1 hM1 ha1 hz1; have h2 := hterm_ge p2 a2 hp2 hM2 ha2 hz2; have h3 := hterm_ge p3 a3 hp3 hM3 ha3 hz3; have hsum : (a0 + a1 + a2 + a3) * (-log M) ≤ a0 * (-log p0) + a1 * (-log p1) + a2 * (-log p2) + a3 * (-log p3) := (by linarith); rw [hsum_a] at hsum; nlinarith [mul_nonneg hexp_pos.le (sub_nonneg.mpr hM_le1)]
private theorem thm1_omega2_mixture (m : ℕ) (w : Fin m → ℝ) (φ : Fin m → (Fin 2 → Bool) → ℝ) (hw : 0 ≤ w) (hw1 : ∑ r, w r = 1) (hφ : ∀ r x, 0 ≤ φ r x ∧ φ r x ≤ π) : let p (s : ℝ) (U : Finset (Fin 2)) := ∑ r, w r * fCube s (φ r) U
    let H (s : ℝ) := ∑ U, negMulLog (p s U)
    (2 - 2 * exp (-1)) * (1 - Finset.univ.sup' (by simp) (p 1)) ≤ 2 * H 1 - deriv H 1 := by
  intro p H; have hlin : ∀ r : Fin m, ∃ dp : Finset (Fin 2) → ℝ, (∀ U, HasDerivAt (fun s => fCube s (φ r) U) (dp U) 1) ∧ (∀ U, fCube 1 (φ r) U = 0 → ∃ C, ∀ᶠ h in nhds (0 : ℝ), fCube (1 + h) (φ r) U ≤ C * |h| ^ 2) ∧ (∑ U : Finset (Fin 2), fCube 1 (φ r) U = 1) ∧ (∑ U : Finset (Fin 2), dp U = 0) ∧ (0 ≤ 2 * fCube 1 (φ r) ∅ - dp ∅) ∧ (∀ U V : Finset (Fin 2), U ≠ ∅ → V ≠ ∅ → U ≠ V → 0 ≤ (2 * fCube 1 (φ r) U - dp U) + (2 * fCube 1 (φ r) V - dp V)) ∧
      (∀ U : Finset (Fin 2), U ≠ ∅ → dp U ≤ 4 * fCube 1 (φ r) U) := fun r => omega2_four_linear (φ r) (hφ r)
  choose dpr hdpr hsq_r hsum1_r hsumd_r ha0_r hapair_r ha4_r using hlin
  let dp (U : Finset (Fin 2)) : ℝ := ∑ r, w r * dpr r U; have hdp : ∀ U, HasDerivAt (fun s => p s U) (dp U) 1 := fun U =>
    HasDerivAt.fun_sum fun r _ => (hdpr r U).const_mul (w r)
  have hp_nn : ∀ s U, 0 ≤ p s U := fun s U => Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (sq_nonneg _); have hp_sq0 : ∀ U, p 1 U = 0 → ∃ C, ∀ᶠ h in nhds (0 : ℝ), p (1 + h) U ≤ C * |h| ^ 2 := fun U h0 => by
    have hzero_r : ∀ r : Fin m, w r * fCube 1 (φ r) U = 0 := fun r =>
      (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => mul_nonneg (hw r') (sq_nonneg _)).mp h0 r (Finset.mem_univ r)
    have hcr : ∀ r : Fin m, ∃ Cr : ℝ, ∀ᶠ h in nhds (0 : ℝ), w r * fCube (1 + h) (φ r) U ≤ Cr * |h| ^ 2 := fun r => by
      rcases mul_eq_zero.mp (hzero_r r) with hwr | hfr
      · exact ⟨0, Filter.Eventually.of_forall fun h => by rw [hwr, zero_mul, zero_mul]⟩
      · obtain ⟨C, hC⟩ := hsq_r r U hfr; exact ⟨w r * C, hC.mono fun h hh => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (hw r)⟩
    choose Cr hCr using hcr; refine ⟨∑ r, Cr r, ?_⟩; have hall : ∀ᶠ h in nhds (0 : ℝ), ∀ r : Fin m, w r * fCube (1 + h) (φ r) U ≤ Cr r * |h| ^ 2 := Filter.eventually_all.mpr hCr; exact hall.mono fun h hh => by dsimp [p]; rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ => hh r
  have hdH : HasDerivAt H (∑ U : Finset (Fin 2), -(dp U * (log (p 1 U) + 1))) 1 := HasDerivAt.fun_sum fun U _ => hasDerivAt_negMulLog_of_sq_bound (fun s => hp_nn s U) (hdp U) (hp_sq0 U); rw [hdH.deriv]; have hsum_dp : ∑ U : Finset (Fin 2), dp U = 0 := by dsimp [dp]; rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun r _ => by rw [← Finset.mul_sum, hsumd_r r, mul_zero]
  have hsum_p1 : ∑ U : Finset (Fin 2), p 1 U = 1 := (by dsimp [p]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hsum1_r, mul_one]; exact hw1); have h2H_sub : 2 * H 1 - ∑ U : Finset (Fin 2), -(dp U * (log (p 1 U) + 1)) = ∑ U : Finset (Fin 2), (2 * p 1 U - dp U) * (-log (p 1 U)) := by
    dsimp [H]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; have h1 : ∑ U : Finset (Fin 2), (2 * negMulLog (p 1 U) - -(dp U * (log (p 1 U) + 1))) = ∑ U : Finset (Fin 2), ((2 * p 1 U - dp U) * (-log (p 1 U)) + dp U) := Finset.sum_congr rfl fun U _ => (by unfold negMulLog; ring); rw [h1, Finset.sum_add_distrib, hsum_dp, add_zero]
  rw [h2H_sub]; have hz_dp : ∀ U, p 1 U = 0 → 2 * p 1 U - dp U = 0 := fun U h0 => by have hmin : IsLocalMin (fun s => p s U) 1 := Filter.Eventually.of_forall fun s => (by change p 1 U ≤ p s U; rw [h0]; exact hp_nn s U); rw [h0, hmin.hasDerivAt_eq_zero (hdp U)]; ring
  have h4 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext U; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  have hsup_eq : Finset.univ.sup' (by simp) (p 1) = max (max (p 1 ∅) (p 1 {0})) (max (p 1 {1}) (p 1 {0, 1})) := by
    have hge : ∀ U : Finset (Fin 2), p 1 U ≤ max (max (p 1 ∅) (p 1 {0})) (max (p 1 {1}) (p 1 {0, 1})) := fun U => by
      have : U ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := h4 ▸ Finset.mem_univ U
      rcases Finset.mem_insert.mp this with rfl | h'
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rcases Finset.mem_insert.mp h' with rfl | h''
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · rcases Finset.mem_insert.mp h'' with rfl | h'''
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · rw [Finset.mem_singleton.mp h''']; exact le_trans (le_max_right _ _) (le_max_right _ _)
    refine le_antisymm (Finset.sup'_le _ _ fun U _ => hge U) ?_
    exact max_le (max_le (Finset.le_sup' (p 1) (Finset.mem_univ ∅)) (Finset.le_sup' (p 1) (Finset.mem_univ {0})))
      (max_le (Finset.le_sup' (p 1) (Finset.mem_univ {1})) (Finset.le_sup' (p 1) (Finset.mem_univ {0, 1})))
  have hsum_4 : ∀ f : Finset (Fin 2) → ℝ, ∑ U : Finset (Fin 2), f U = f ∅ + f {0} + f {1} + f {0, 1} := fun f => (by rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring); rw [hsup_eq, hsum_4]; rw [hsum_4] at hsum_p1 hsum_dp; have ha0 : 0 ≤ 2 * p 1 ∅ - dp ∅ := by
    have h1 : 2 * p 1 ∅ - dp ∅ = ∑ r, w r * (2 * fCube 1 (φ r) ∅ - dpr r ∅) := by dsimp [p, dp]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [h1]; exact Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (ha0_r r)
  have hapair : ∀ U V : Finset (Fin 2), U ≠ ∅ → V ≠ ∅ → U ≠ V → 0 ≤ (2 * p 1 U - dp U) + (2 * p 1 V - dp V) := fun U V hU hV hUV => by
    have h1 : (2 * p 1 U - dp U) + (2 * p 1 V - dp V) = ∑ r, w r * ((2 * fCube 1 (φ r) U - dpr r U) + (2 * fCube 1 (φ r) V - dpr r V)) := by
      dsimp [p, dp]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [h1]; exact Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (hapair_r r U V hU hV hUV)
  have ha4 : ∀ U : Finset (Fin 2), U ≠ ∅ → -2 * p 1 U ≤ 2 * p 1 U - dp U := fun U hU => by
    have h1 : 4 * p 1 U - dp U = ∑ r, w r * (4 * fCube 1 (φ r) U - dpr r U) := by dsimp [p, dp]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
    have hnn : 0 ≤ 4 * p 1 U - dp U := (by rw [h1]; exact Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (by linarith [ha4_r r U hU])); linarith
  exact omega2_mix_core (hp_nn 1 ∅) (hp_nn 1 {0}) (hp_nn 1 {1}) (hp_nn 1 {0, 1}) hsum_p1 (by linarith)
    ha0 (hapair {0} {1} (by decide) (by decide) (by decide)) (hapair {0} {0, 1} (by decide) (by decide) (by decide))
    (hapair {1} {0, 1} (by decide) (by decide) (by decide)) (ha4 {0} (by decide)) (ha4 {1} (by decide)) (ha4 {0, 1} (by decide))
    (hz_dp ∅) (hz_dp {0}) (hz_dp {1}) (hz_dp {0, 1})
private theorem thm1_two_bit_marginal {n : ℕ} (φ : (Fin n → Bool) → ℝ) (i j : Fin n) (hij : i ≠ j) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : let V (s : ℝ) := ∑ a : Bool, ∑ b : Bool, negMulLog (∑ S : Finset (Fin n) with (i ∈ S ↔ a) ∧ (j ∈ S ↔ b), fCube s φ S)
    deriv V 1 ≤ 2 * V 1 := by
  intro V; have hcardB : Fintype.card (Fin n → Bool) = 2 ^ n := (by simp); let eIdx : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq hcardB).symm; let w : Fin (2 ^ n) → ℝ := fun _ => (2 : ℝ)⁻¹ ^ n; let φr : Fin (2 ^ n) → (Fin 2 → Bool) → ℝ := fun r u => φ (update (update (eIdx r) i (u 0)) j (u 1)); have hw0 : 0 ≤ w := fun _ => by dsimp [w]; positivity
  have hw1 : ∑ r : Fin (2 ^ n), w r = 1 := (by dsimp [w]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]; exact mul_inv_cancel₀ (by positivity)); have hφr : ∀ r u, 0 ≤ φr r u ∧ φr r u ≤ π := fun r u => hφ _; have hmix := thm1_omega2_mixture (2 ^ n) w φr hw0 hw1 hφr; dsimp only at hmix; have hmarg_eq : ∀ (s : ℝ) (a b : Bool),
      let U : Finset (Fin 2) := (if a then {0} else ∅) ∪ (if b then {1} else ∅); ∑ S : Finset (Fin n) with (i ∈ S ↔ a) ∧ (j ∈ S ↔ b), fCube s φ S = ∑ r : Fin (2 ^ n), w r * fCube s (φr r) U := fun s a b => by
    intro U; let g : (Fin n → Bool) → ℂ := fun x => expI (s * φ x); let cF : Finset (Fin n) → ℂ := fun S => ((2 : ℂ)⁻¹ ^ n) * ∑ x, g x * ↑(chi S x); let h : (Fin n → Bool) → ℂ := fun z => ((2 : ℂ)⁻¹ ^ 2) * ∑ u : Fin 2 → Bool, g (update (update z i (u 0)) j (u 1)) * ↑(chi U u); have hrhs : ∑ r : Fin (2 ^ n), w r * fCube s (φr r) U = (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, ‖h z‖ ^ 2 := by
      dsimp [w, fCube, φr, h, g]; rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp eIdx (fun z => ‖((2 : ℂ)⁻¹ ^ 2) * ∑ u : Fin 2 → Bool, expI (s * φ (update (update z i (u 0)) j (u 1))) * ↑(chi U u)‖ ^ 2)
    rw [hrhs]; have hre_cF : ∀ (F : (Fin n → Bool) → ℂ) (S : Finset (Fin n)), (((2 : ℂ)⁻¹ ^ n) * ∑ x, F x * ↑(chi S x)).re = fh (fun x => (F x).re) S := fun F S => by
      rw [Complex.mul_re, show (((2 : ℂ)⁻¹ ^ n) : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]; unfold fh avg; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have him_cF : ∀ (F : (Fin n → Bool) → ℂ) (S : Finset (Fin n)), (((2 : ℂ)⁻¹ ^ n) * ∑ x, F x * ↑(chi S x)).im = fh (fun x => (F x).im) S := fun F S => by
      rw [Complex.mul_im, show (((2 : ℂ)⁻¹ ^ n) : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]; unfold fh avg; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hinv_g : ∀ x, g x = ∑ S : Finset (Fin n), cF S * ↑(chi S x) := fun x => by
      apply Complex.ext
      · rw [Complex.re_sum]
        trans (∑ S, fh (fun y => (g y).re) S * chi S x)
        · exact fourier_inversion (fun y => (g y).re) x
        · refine Finset.sum_congr rfl fun S _ => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_cF]
      · rw [Complex.im_sum]
        trans (∑ S, fh (fun y => (g y).im) S * chi S x)
        · exact fourier_inversion (fun y => (g y).im) x
        · refine Finset.sum_congr rfl fun S _ => by rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, him_cF]
    have hh_exp : ∀ z, h z = ∑ S : Finset (Fin n) with (i ∈ S ↔ a) ∧ (j ∈ S ↔ b), cF S * ↑(chi ((S.erase i).erase j) z) := fun z => by
      dsimp [h]; simp_rw [hinv_g, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_; have hchi_split : ∀ u : Fin 2 → Bool, chi S (update (update z i (u 0)) j (u 1)) = chi ((S.erase i).erase j) z * (if i ∈ S then sgn (u 0) else 1) * (if j ∈ S then sgn (u 1) else 1) := fun u => by
        unfold chi; have h1 : ∏ k ∈ (S.erase i).erase j, sgn (update (update z i (u 0)) j (u 1) k) = ∏ k ∈ (S.erase i).erase j, sgn (z k) := Finset.prod_congr rfl fun k hk => (by simp [Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_erase.mp hk).2]); by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩; rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase (S.erase i) _ hj', Function.update_of_ne hij, Function.update_self, Function.update_self, h1, if_pos hi, if_pos hj]; ring
        · have hej : (S.erase i).erase j = S.erase i := Finset.erase_eq_of_notMem fun hm => hj (Finset.mem_erase.mp hm).2; rw [hej] at h1 ⊢; rw [← Finset.mul_prod_erase S _ hi, Function.update_of_ne hij, Function.update_self, h1, if_pos hi, if_neg hj]; ring
        · have hei : S.erase i = S := Finset.erase_eq_of_notMem hi; rw [hei] at h1 ⊢; rw [← Finset.mul_prod_erase S _ hj, Function.update_self, h1, if_neg hi, if_pos hj]; ring
        · have he : (S.erase i).erase j = S := (by rw [Finset.erase_eq_of_notMem hi, Finset.erase_eq_of_notMem hj]); rw [he] at h1 ⊢; rw [h1, if_neg hi, if_neg hj]; ring
      have hsum_u : ∑ u : Fin 2 → Bool, (if i ∈ S then sgn (u 0) else 1) * (if j ∈ S then sgn (u 1) else 1) * chi U u = if (i ∈ S ↔ a) ∧ (j ∈ S ↔ b) then (4 : ℝ) else 0 := by
        rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin 2 => Bool), Fintype.sum_prod_type, Fintype.sum_bool]
        have h1 : ∀ b0 : Bool, ∑ y : Fin 1 → Bool, (if i ∈ S then sgn ((Fin.consEquiv (fun _ : Fin 2 => Bool) (b0, y)) 0) else 1) * (if j ∈ S then sgn ((Fin.consEquiv (fun _ : Fin 2 => Bool) (b0, y)) 1) else 1) * chi U (Fin.consEquiv (fun _ : Fin 2 => Bool) (b0, y)) = ∑ b1 : Bool, (if i ∈ S then sgn b0 else 1) * (if j ∈ S then sgn b1 else 1) * chi U (Fin.cons b0 fun _ => b1) := fun b0 => by
          rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]; refine Finset.sum_congr rfl fun b1 _ => rfl
        simp_rw [h1, Fintype.sum_bool]; dsimp [U, chi]; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> cases a <;> cases b <;> norm_num [hi, hj, sgn]
      have hterm : ∑ u : Fin 2 → Bool, cF S * ↑(chi S (update (update z i (u 0)) j (u 1))) * ↑(chi U u) = cF S * ↑(chi ((S.erase i).erase j) z) * ↑(∑ u : Fin 2 → Bool, (if i ∈ S then sgn (u 0) else 1) * (if j ∈ S then sgn (u 1) else 1) * chi U u) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [hchi_split u]; push_cast; ring
      rw [hterm, hsum_u]; split_ifs <;> push_cast <;> ring
    have hparseval_C : (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, ‖h z‖ ^ 2 = ∑ T : Finset (Fin n), ‖((2 : ℂ)⁻¹ ^ n) * ∑ z : Fin n → Bool, h z * ↑(chi T z)‖ ^ 2 := by
      have hL : (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, ‖h z‖ ^ 2 = avg (fun z => (h z).re ^ 2) + avg (fun z => (h z).im ^ 2) := by
        rw [← avg_add]; unfold avg; congr 1; exact Finset.sum_congr rfl fun z _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hL, ← parseval (fun z => (h z).re), ← parseval (fun z => (h z).im), ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun T _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre_cF, him_cF]; ring
    rw [hparseval_C]; have hcoeff : ∀ T : Finset (Fin n), ((2 : ℂ)⁻¹ ^ n) * ∑ z, h z * ↑(chi T z) = if i ∉ T ∧ j ∉ T then cF (T ∪ (if a then {i} else ∅) ∪ (if b then {j} else ∅)) else 0 := fun T => by
      simp_rw [hh_exp, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]; have hS : ∀ S : Finset (Fin n), ((2 : ℂ)⁻¹ ^ n) * ∑ z, cF S * ↑(chi ((S.erase i).erase j) z) * ↑(chi T z) = if (S.erase i).erase j = T then cF S else 0 := fun S => by
        have h1 : ∑ z, cF S * ↑(chi ((S.erase i).erase j) z) * ↑(chi T z) = cF S * ↑(∑ z, chi ((S.erase i).erase j) z * chi T z) := by
          rw [Complex.ofReal_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by push_cast; ring
        rw [h1, show ((2 : ℂ)⁻¹ ^ n) * (cF S * ↑(∑ z, chi ((S.erase i).erase j) z * chi T z)) = cF S * ↑(avg fun z => chi ((S.erase i).erase j) z * chi T z) by unfold avg; push_cast; ring, avg_chi_mul_chi]; split_ifs <;> simp
      simp_rw [hS]; by_cases hT : i ∉ T ∧ j ∉ T
      · rw [if_pos hT]; set S0 := T ∪ (if a then {i} else ∅) ∪ (if b then {j} else ∅)
        have hS0_mem : S0 ∈ Finset.univ.filter fun S : Finset (Fin n) => (i ∈ S ↔ a) ∧ (j ∈ S ↔ b) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases a <;> cases b <;> simp [S0, hT.1, hT.2, hij, hij.symm]⟩
        have hS0_er : (S0.erase i).erase j = T := by
          ext k; by_cases hki : k = i
          · subst hki; simp [hT.1]
          · by_cases hkj : k = j
            · subst hkj; simp [hT.2]
            · cases a <;> cases b <;> simp [S0, hki, hkj]
        rw [Finset.sum_eq_single S0]
        · rw [if_pos hS0_er]
        · intro S hS hne; rw [if_neg]; intro her; apply hne; rcases (Finset.mem_filter.mp hS).2 with ⟨hiS, hjS⟩
          ext k; by_cases hki : k = i
          · subst hki; cases a <;> cases b <;> simp_all [S0]
          · by_cases hkj : k = j
            · subst hkj; cases a <;> cases b <;> simp_all [S0]
            · have hk := Finset.ext_iff.mp her k; cases a <;> cases b <;> simpa [S0, hki, hkj] using hk
        · intro hn; exact (hn hS0_mem).elim
      · rw [if_neg hT]; refine Finset.sum_eq_zero fun S _ => if_neg fun her => hT ?_; rw [← her]; simp [hij]
    simp_rw [hcoeff]; have hsq_ite : ∀ T : Finset (Fin n), ‖if i ∉ T ∧ j ∉ T then cF (T ∪ (if a then {i} else ∅) ∪ (if b then {j} else ∅)) else 0‖ ^ 2 = if i ∉ T ∧ j ∉ T then fCube s φ (T ∪ (if a then {i} else ∅) ∪ (if b then {j} else ∅)) else 0 := fun T => by split_ifs <;> simp [fCube, cF, g]
    simp_rw [hsq_ite, ← Finset.sum_filter]; symm; refine Finset.sum_bij (fun T _ => T ∪ (if a then {i} else ∅) ∪ (if b then {j} else ∅)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro T hT; rcases (Finset.mem_filter.mp hT).2 with ⟨hiT, hjT⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases a <;> cases b <;> simp [hiT, hjT, hij, hij.symm]⟩
    · intro T1 h1 T2 h2 heq; rcases (Finset.mem_filter.mp h1).2 with ⟨hi1, hj1⟩; rcases (Finset.mem_filter.mp h2).2 with ⟨hi2, hj2⟩
      ext k; have hk := Finset.ext_iff.mp heq k; by_cases hki : k = i; · subst hki; simp [hi1, hi2]
      · by_cases hkj : k = j
        · subst hkj; simp [hj1, hj2]
        · cases a <;> cases b <;> simpa [hki, hkj] using hk
    · intro S hS; rcases (Finset.mem_filter.mp hS).2 with ⟨hiS, hjS⟩
      refine ⟨(S.erase i).erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij]⟩, ?_⟩
      ext k; by_cases hki : k = i; · subst hki; cases a <;> cases b <;> simp [hiS, hij]
      · by_cases hkj : k = j
        · subst hkj; cases a <;> cases b <;> simp [hjS, hij.symm]
        · cases a <;> cases b <;> simp [hki, hkj]
  have hV_eq : V = fun s => ∑ U : Finset (Fin 2), negMulLog (∑ r, w r * fCube s (φr r) U) := funext fun s => by
    dsimp [V]; simp_rw [hmarg_eq s]; have h4 : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
      ext U; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
      · right; right; right; ext k; fin_cases k <;> simp [h0, h1]
      · right; left; ext k; fin_cases k <;> simp [h0, h1]
      · right; right; left; ext k; fin_cases k <;> simp [h0, h1]
      · left; ext k; fin_cases k <;> simp [h0, h1]
    simp only [Finset.sum_pair (by decide : true ≠ false), Bool.false_eq_true, ite_true, ite_false, Finset.empty_union, Finset.union_empty]; rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; have u11 : ({0} : Finset (Fin 2)) ∪ {1} = {0, 1} := (by decide); rw [u11]; ring
  rw [hV_eq]; have hsup_le1 : Finset.univ.sup' (by simp) (fun U => ∑ r, w r * fCube 1 (φr r) U) ≤ 1 := Finset.sup'_le _ _ fun U _ => by
    have hle : ∑ r, w r * fCube 1 (φr r) U ≤ ∑ r, w r * 1 := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by obtain ⟨_, _, _, hsum1, _⟩ := omega2_four_linear (φr r) (hφr r); (conv_rhs => rw [← hsum1]); exact Finset.single_le_sum (f := fun V => fCube 1 (φr r) V) (fun _ _ => sq_nonneg _) (Finset.mem_univ U)) (hw0 r)
    simp_rw [mul_one] at hle; linarith
  have he_lt : exp (-1) ≤ 1 := (by rw [exp_neg]; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_d9])); have hfloor_nn : 0 ≤ (2 - 2 * exp (-1)) * (1 - Finset.univ.sup' (by simp) (fun U => ∑ r, w r * fCube 1 (φr r) U)) := mul_nonneg (by linarith) (by linarith); linarith
/-! #### Part 1D: Purely Analytic Full-Circle Squaring on `ZMod 4`, `Ω_2`, & All `|G| = 4` Groups (`P69-2A(2)`) -/
private lemma flow_to_quarter_squaring {G : Type} [AddCommGroup G] [Fintype G] (hflow : ∀ φ : G → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ π) → deriv (fun s : ℝ => entG (expI ∘ (s • φ))) 1 ≤ 2 * entG (expI ∘ φ)) (ψ : G → ℝ) (hψ : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ π / 2) : entG ((expI ∘ ψ) ^ 2) ≤ 4 * entG (expI ∘ ψ) := by
  let H : ℝ → ℝ := fun t => entG (expI ∘ (t • ψ)); let F : ℝ → ℝ := fun t => H t / t ^ 2; have hcont_H : Continuous H := by unfold H entG fG; refine continuous_finsetSum _ fun χ _ => continuous_negMulLog.comp ?_; refine (Continuous.norm ?_).pow 2; refine continuous_const.mul (continuous_finsetSum _ fun x _ => ?_); exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).mul continuous_const
  have hcont : ContinuousOn F (Set.Icc 1 2) := hcont_H.continuousOn.div (continuousOn_pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1]); have hd_H : ∀ t : ℝ, DifferentiableAt ℝ H t := fun t => by
    unfold H entG; refine DifferentiableAt.fun_sum fun χ _ => ?_; have hz : HasDerivAt (fun s : ℝ => fG (expI ∘ (s • ψ)) χ) ((Fintype.card G : ℂ)⁻¹ * ∑ x : G, Complex.I * (ψ x : ℂ) * expI (t * ψ x) * star (χ x)) t := (HasDerivAt.fun_sum fun x _ => (hasDerivAt_expI_mul t (ψ x)).mul_const (star (χ x))).const_mul _; have hp' : DifferentiableAt ℝ (fun s : ℝ => ‖fG (expI ∘ (s • ψ)) χ‖ ^ 2) t := by
      have hC : (fun s : ℝ => ‖fG (expI ∘ (s • ψ)) χ‖ ^ 2) = fun s : ℝ => (fG (expI ∘ (s • ψ)) χ).re ^ 2 + (fG (expI ∘ (s • ψ)) χ).im ^ 2 := funext fun s => (by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring); rw [hC]; exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz).pow 2).add ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz).pow 2) |>.differentiableAt
    exact (hasDerivAt_negMulLog_of_sq_bound (fun _ => sq_nonneg _) hp'.hasDerivAt (sq_bound_of_norm_sq hz)).differentiableAt
  have hanti : AntitoneOn F (Set.Icc 1 2) := antitoneOn_of_deriv_nonpos (convex_Icc 1 2) hcont
    (fun t ht => ((hd_H t).div (differentiableAt_pow 2) (pow_ne_zero 2 (by rw [interior_Icc] at ht; linarith [ht.1]))).differentiableWithinAt)
    fun t ht => by
      rw [interior_Icc] at ht; have ht0 : 0 < t := by linarith [ht.1]
      have hdF : HasDerivAt F ((deriv H t * t - 2 * H t) / t ^ 3) t := ((hd_H t).hasDerivAt.fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0.ne')).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [ht0.ne']); rw [hdF.deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (pow_nonneg ht0.le 3); have hscale : (fun s : ℝ => entG (expI ∘ (s • (t • ψ)))) = fun s => H (s * t) := funext fun s => by unfold H; congr 1; ext x; simp [mul_assoc]
      have hchain : HasDerivAt (fun s => H (s * t)) (deriv H t * t) 1 := by have h1 : HasDerivAt (fun s : ℝ => s * t) t 1 := (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const t); have h2 := (hd_H (1 * t)).hasDerivAt.comp (1 : ℝ) h1; rw [one_mul] at h2; exact h2
      have hfl := hflow (t • ψ) (fun x => ⟨mul_nonneg ht0.le (hψ x).1, by dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [(hψ x).1, (hψ x).2, ht.1, ht.2]⟩); rw [hscale, hchain.deriv] at hfl; have hH_t : entG (expI ∘ (t • ψ)) = H t := rfl; linarith
  have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) ≤ 2); have hsq : (expI ∘ ψ) ^ 2 = expI ∘ ((2 : ℝ) • ψ) := funext fun x => (by simp [Pi.pow_apply, expI_sq]); dsimp [F, H] at hle; rw [one_smul, one_pow, div_one] at hle; rw [hsq]; linarith
private lemma sin_ge_chord {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π / 4) : (2 * √2 / π) * u ≤ Real.sin u := by
  have hpi : 0 < π := Real.pi_pos; have hconc : ConcaveOn ℝ (Set.Icc 0 (π / 4)) Real.sin := concaveOn_of_deriv2_nonpos (convex_Icc 0 (π / 4)) Real.continuous_sin.continuousOn
    (fun _ _ => Real.differentiableAt_sin.differentiableWithinAt)
    (fun t _ => by rw [show deriv Real.sin = Real.cos from funext fun x => (Real.hasDerivAt_sin x).deriv]; exact Real.differentiableAt_cos.differentiableWithinAt)
    (fun t ht => by rw [interior_Icc] at ht; change deriv (deriv Real.sin) t ≤ 0; rw [show deriv Real.sin = Real.cos from funext fun x => (Real.hasDerivAt_sin x).deriv, (Real.hasDerivAt_cos t).deriv]; exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2])))
  set lam := u / (π / 4); have hlam0 : 0 ≤ lam := div_nonneg hu0 (by linarith); have hlam1 : 0 ≤ 1 - lam := (by dsimp [lam]; rw [sub_nonneg, div_le_one (by linarith)]; exact hu1); have hc := hconc.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hlam1 hlam0 (by ring); have hcomb : (1 - lam) • (0 : ℝ) + lam • (π / 4) = u := (by dsimp [lam]; field_simp [hpi.ne']; ring); rw [hcomb, Real.sin_zero, Real.sin_pi_div_four] at hc; simp only [smul_eq_mul, mul_zero, zero_add] at hc
  have heq : lam * (√2 / 2) = (2 * √2 / π) * u := (by dsimp [lam]; field_simp [hpi.ne']; ring); linarith
private lemma four_pt_small_Y_bound {M Y p0 p2 p1 p3 a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hc1 : c ≤ π / 2) (ha_half : a ≤ π / 2) (hb_half : b ≤ π / 2) (hM : M = (Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2) / 2) (hY : Y = (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) / 2) (hp0 : p0 = (M + Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 2) (hp1_nn : 0 ≤ p1) (hp3_nn : 0 ≤ p3) (h13 : p1 + p3 = Y) (h02 : p0 + p2 = M) (hMY : M + Y = 1) (hY8 : Y < 1 / 8) (hgt : π / 2 < a ∨ π / 2 < b ∨ π / 2 < (a + b) / 2 + c) (hh2_ge_pt : ∀ t q : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ q → q ≤ 1 - t → h2 t ≤ h2 q) : 2 * log 2 ≤ 4 * (negMulLog p0 + negMulLog p2 + negMulLog p1 + negMulLog p3) := by
  have hM_gt : 7 / 8 < M := (by linarith only [hMY, hY8]); have hab_lt : (a + b) / 2 < π / 4 := by
    have hsa := sin_ge_chord (u := a / 2) (by linarith only [ha0]) (by linarith only [ha_half]); have hsb := sin_ge_chord (u := b / 2) (by linarith only [hb0]) (by linarith only [hb_half]); have hY_ge : 2 / π ^ 2 * ((a + b) / 2) ^ 2 ≤ Y := by
      rw [hY]; have h1 : (2 * √2 / π * (a / 2)) ^ 2 ≤ Real.sin (a / 2) ^ 2 := (by have hnn : 0 ≤ 2 * √2 / π * (a / 2) := (by positivity); nlinarith only [hsa, hnn]); have h2 : (2 * √2 / π * (b / 2)) ^ 2 ≤ Real.sin (b / 2) ^ 2 := by have hnn : 0 ≤ 2 * √2 / π * (b / 2) := (by positivity); nlinarith only [hsb, hnn]
      have hsum_sq : (2 * √2 / π * (a / 2)) ^ 2 + (2 * √2 / π * (b / 2)) ^ 2 = (2 / π ^ 2) * (a ^ 2 + b ^ 2) := (by rw [mul_pow, mul_pow, div_pow, mul_pow, sq_sqrt (by norm_num)]; field_simp [Real.pi_pos.ne']); have hcs : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := (by nlinarith only [sq_nonneg (a - b)]); have hpi2 : 0 ≤ 2 / π ^ 2 := (by positivity); nlinarith only [h1, h2, hsum_sq, hcs, hpi2]
    have hsq : ((a + b) / 2) ^ 2 < (π / 4) ^ 2 := (by have hlt8 : 2 / π ^ 2 * ((a + b) / 2) ^ 2 < 1 / 8 := (by linarith only [hY_ge, hY8]); have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos; rw [div_mul_eq_mul_div, div_lt_iff₀ hpi2] at hlt8; linarith only [hlt8]); nlinarith only [hsq, show 0 ≤ (a + b) / 2 by linarith only [ha0, hb0], Real.pi_pos]
  have hc_gt : π / 4 < c := by
    rcases hgt with h | h | h
    · linarith only [h, ha_half]
    · linarith only [h, hb_half]
    · linarith only [h, hab_lt]
  have hcos_c_lt : Real.cos c < 5 / 7 := by have h1 : Real.cos c < Real.cos (π / 4) := Real.strictAntiOn_cos ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ ⟨by linarith only [hc0], by linarith only [hc1, Real.pi_pos]⟩ hc_gt; rw [Real.cos_pi_div_four] at h1; have h2 : √2 / 2 < 5 / 7 := (by nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]); linarith only [h1, h2]
  have hMp : 0 < M := (by linarith only [hM_gt]); have hM_le1 : M ≤ 1 := (by linarith only [hMY, h13, hp1_nn, hp3_nn]); set q0 := p0 / M; have hq0_range : 1 / 7 ≤ q0 ∧ q0 ≤ 6 / 7 := by
    have hcc : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hc0, Real.pi_pos], hc1⟩; have hca : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha0, Real.pi_pos], by linarith only [ha_half, Real.pi_pos]⟩; have hcb : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hb0, Real.pi_pos], by linarith only [hb_half, Real.pi_pos]⟩
    have hprod_le : Real.cos (a / 2) * Real.cos (b / 2) ≤ M := (by rw [hM]; nlinarith only [sq_nonneg (Real.cos (a / 2) - Real.cos (b / 2))]); have hr_le : Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c ≤ M * (5 / 7) := (mul_le_mul_of_nonneg_right hprod_le hcc).trans (mul_le_mul_of_nonneg_left hcos_c_lt.le hMp.le); have hr_nn : 0 ≤ Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c := mul_nonneg (mul_nonneg hca hcb) hcc
    dsimp [q0]; rw [hp0]; constructor <;> [rw [le_div_iff₀ hMp]; rw [div_le_iff₀ hMp]] <;> linarith only [hr_le, hr_nn]
  have hH_ge_Mq0 : M * h2 q0 ≤ negMulLog p0 + negMulLog p2 + negMulLog p1 + negMulLog p3 := by
    have hp0_eq : p0 = M * q0 := (mul_div_cancel₀ p0 hMp.ne').symm; have hp2_eq : p2 = M * (1 - q0) := (by dsimp [q0]; field_simp [hMp.ne']; linarith only [h02]); have h02_eq : negMulLog p0 + negMulLog p2 = M * h2 q0 + negMulLog M := by rw [hp0_eq, hp2_eq, negMulLog_mul_pos hMp (by linarith only [hq0_range.1]), negMulLog_mul_pos hMp (by linarith only [hq0_range.2])]; unfold h2 negMulLog; ring
    have hnmlM : 0 ≤ negMulLog M := (by unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hMp.le (log_nonpos hMp.le hM_le1))); have hnml1 : 0 ≤ negMulLog p1 := by
      rcases hp1_nn.eq_or_lt with h0 | hp
      · rw [← h0, negMulLog_zero]
      · unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le (by linarith only [h13, hp3_nn, hY8])))
    have hnml3 : 0 ≤ negMulLog p3 := by
      rcases hp3_nn.eq_or_lt with h0 | hp
      · rw [← h0, negMulLog_zero]
      · unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le (by linarith only [h13, hp1_nn, hY8])))
    linarith only [h02_eq, hnmlM, hnml1, hnml3]
  have hh2_17 : h2 (1 / 7) ≤ h2 q0 := hh2_ge_pt (1 / 7) q0 (by norm_num) (by norm_num) hq0_range.1 (by linarith only [hq0_range.2]); have h72 : 2 * log 2 ≤ (7 / 2) * h2 (1 / 7) := by
    have heq : (7 / 2) * h2 (1 / 7) - 2 * log 2 = (1 / 2) * log ((7 : ℝ) ^ 7 / (16 * 6 ^ 6)) := by
      have h17 : log (1 / 7 : ℝ) = -log 7 := (by rw [one_div, log_inv]); have h67 : log (6 / 7 : ℝ) = log 6 - log 7 := log_div (by norm_num) (by norm_num); have hrhs : log ((7 : ℝ) ^ 7 / (16 * 6 ^ 6)) = 7 * log 7 - 4 * log 2 - 6 * log 6 := by rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow, log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; ring
      unfold h2 negMulLog; rw [show (1 : ℝ) - 1 / 7 = 6 / 7 by norm_num, h17, h67, hrhs]; ring
    have hpos : 0 ≤ log ((7 : ℝ) ^ 7 / (16 * 6 ^ 6)) := log_nonneg ((one_le_div (by positivity)).mpr (by norm_num)); linarith only [heq, hpos]
  have hh2_nn : 0 ≤ h2 (1 / 7) := (by linarith only [h72, log_pos one_lt_two]); nlinarith only [hH_ge_Mq0, hh2_17, h72, hM_gt, hh2_nn]
private lemma four_pt_full_circle_bound {M Y p0 p2 p1 p3 a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ π) (hb0 : 0 ≤ b) (hb1 : b ≤ π) (hc0 : 0 ≤ c) (hc1 : c ≤ π / 2) (hmin : a ≤ π / 2 ∨ b ≤ π / 2) (hM : M = (Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2) / 2) (hY : Y = (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) / 2) (hp0 : p0 = (M + Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 2) (hp2 : p2 = (M - Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 2) (hp0_nn : 0 ≤ p0) (hp2_nn : 0 ≤ p2) (hp1_nn : 0 ≤ p1) (hp3_nn : 0 ≤ p3) (h13 : p1 + p3 = Y) (hgt : π / 2 < a ∨ π / 2 < b ∨ π / 2 < (a + b) / 2 + c) : 2 * log 2 ≤ 4 * (negMulLog p0 + negMulLog p2 + negMulLog p1 + negMulLog p3) := by
  have hMY : M + Y = 1 := (by rw [hM, hY]; linarith [Real.sin_sq_add_cos_sq (a / 2), Real.sin_sq_add_cos_sq (b / 2)]); have hM0 : 0 ≤ M := (by rw [hM]; positivity); have hY0 : 0 ≤ Y := (by rw [hY]; positivity); have h02 : p0 + p2 = M := (by rw [hp0, hp2]; ring); have hH_ge_h2M : h2 M ≤ negMulLog p0 + negMulLog p2 + negMulLog p1 + negMulLog p3 := by
    have h1 := negMulLog_add_le hp0_nn hp2_nn; rw [h02] at h1; have h2' := negMulLog_add_le hp1_nn hp3_nn; rw [h13] at h2'; unfold h2; rw [show 1 - M = Y by linarith]; linarith
  have hh2_ge_pt : ∀ t q : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ q → q ≤ 1 - t → h2 t ≤ h2 q := fun t q ht0 ht1 htq hqt => by
    have hsym : h2 (1 - t) = h2 t := by unfold h2; ring_nf
    rcases lt_or_eq_of_le (show 2 * t ≤ 1 by linarith) with hlt | heq
    · have hpos : 0 < 1 - 2 * t := by linarith
      let lam := (q - t) / (1 - 2 * t); have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hpos.le; have hlam1 : 0 ≤ 1 - lam := (by dsimp [lam]; rw [sub_nonneg, div_le_one hpos]; linarith); have hcomb : (1 - lam) • t + lam • (1 - t) = q := by change (1 - lam) * t + lam * (1 - t) = q; have hmul : lam * (1 - 2 * t) = q - t := div_mul_cancel₀ _ hpos.ne'; linarith only [hmul]
      have hc := h2_concaveOn.2 (show t ∈ Set.Icc 0 1 from ⟨ht0, by linarith⟩) (show 1 - t ∈ Set.Icc 0 1 from ⟨by linarith, by linarith⟩) hlam1 hlam0 (by ring); rw [hcomb, hsym] at hc; simp only [smul_eq_mul] at hc; linarith
    · rw [show q = 1 / 2 by linarith, show t = 1 / 2 by linarith]
  have h4h2_18 : 2 * log 2 ≤ 4 * h2 (1 / 8) := by
    have heq : 4 * h2 (1 / 8) - 2 * log 2 = (1 / 2) * log ((8 : ℝ) ^ 8 / (16 * 7 ^ 7)) := by
      have h18 : log (1 / 8 : ℝ) = -3 * log 2 := (by rw [one_div, log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring); have h78l : log (7 / 8 : ℝ) = log 7 - 3 * log 2 := by rw [log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring
      have hrhs : log ((8 : ℝ) ^ 8 / (16 * 7 ^ 7)) = 20 * log 2 - 7 * log 7 := (by rw [log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity), log_pow, log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, log_pow]; push_cast; ring); unfold h2 negMulLog; rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, h18, h78l, hrhs]; ring
    have hpos : 0 ≤ log ((8 : ℝ) ^ 8 / (16 * 7 ^ 7)) := log_nonneg ((one_le_div (by positivity)).mpr (by norm_num)); linarith
  by_cases hmax : π / 2 < a ∨ π / 2 < b
  · have hM_range : 1 / 4 ≤ M ∧ M ≤ 3 / 4 := by
      have hle_half : ∀ u, π / 2 < u → u ≤ π → Real.cos (u / 2) ^ 2 ≤ 1 / 2 := fun u hu0 hu1 => by have hc_le : Real.cos (u / 2) ≤ Real.cos (π / 4) := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith); have hc_nn : 0 ≤ Real.cos (u / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩; rw [Real.cos_pi_div_four] at hc_le; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
      have hge_half : ∀ u, 0 ≤ u → u ≤ π / 2 → 1 / 2 ≤ Real.cos (u / 2) ^ 2 := fun u hu0 hu1 => by have hc_ge : Real.cos (π / 4) ≤ Real.cos (u / 2) := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith); rw [Real.cos_pi_div_four] at hc_ge; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
      rcases hmin with ha_s | hb_s <;> rcases hmax with ha_l | hb_l
      · linarith
      · have h1 := hge_half a ha0 ha_s; have h2 := hle_half b hb_l hb1; have h3 : Real.cos (a / 2) ^ 2 ≤ 1 := (by nlinarith [Real.sin_sq_add_cos_sq (a / 2)]); rw [hM]; constructor <;> linarith [sq_nonneg (Real.cos (b / 2))]
      · have h1 := hle_half a ha_l ha1; have h2 := hge_half b hb0 hb_s; have h3 : Real.cos (b / 2) ^ 2 ≤ 1 := (by nlinarith [Real.sin_sq_add_cos_sq (b / 2)]); rw [hM]; constructor <;> linarith [sq_nonneg (Real.cos (a / 2))]
      · linarith
    have hh := hh2_ge_pt (1 / 8) M (by norm_num) (by norm_num) (by linarith) (by linarith); linarith
  · push Not at hmax
    by_cases hY8 : 1 / 8 ≤ Y
    · have hY_half : Y ≤ 1 / 2 := by
        have h1 : Real.sin (a / 2) ^ 2 ≤ 1 / 2 := by have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith : a / 2 ≤ π / 4); rw [Real.sin_pi_div_four] at hs; have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := a / 2) (by linarith) (by linarith [Real.pi_pos]); nlinarith only [hs, hnn, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
        have h2 : Real.sin (b / 2) ^ 2 ≤ 1 / 2 := (by have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith : b / 2 ≤ π / 4); rw [Real.sin_pi_div_four] at hs; have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := b / 2) (by linarith) (by linarith [Real.pi_pos]); nlinarith only [hs, hnn, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]); rw [hY]; linarith
      have hh := hh2_ge_pt (1 / 8) M (by norm_num) (by norm_num) (by linarith) (by linarith); linarith
    · push Not at hY8; exact four_pt_small_Y_bound ha0 hb0 hc0 hc1 hmax.1 hmax.2 hM hY hp0 hp1_nn hp3_nn h13 h02 hMY hY8 hgt hh2_ge_pt
private lemma entG_le_log_card_dual {G : Type} [AddCommGroup G] [Fintype G] (u : G → ℂ) (hu1 : ∀ x, ‖u x‖ = 1) : entG u ≤ log (Fintype.card (AddChar G ℂ) : ℝ) := by
  have hsum : ∑ χ : AddChar G ℂ, ‖fG u χ‖ ^ 2 = 1 := (by rw [addChar_parseval]; simp_rw [hu1, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; exact inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'); have hj := jensen_ent_card Finset.univ (fun χ : AddChar G ℂ => ‖fG u χ‖ ^ 2) (fun _ _ => sq_nonneg _) (by rw [hsum]; exact zero_lt_one); rw [hsum, one_mul, negMulLog_one, add_zero, Finset.card_univ] at hj; exact hj.2
private lemma entG_mul_char_sq {G : Type} [AddCommGroup G] [Fintype G] (η : AddChar G ℂ) (u : G → ℂ) : entG ((fun x => η x * u x) ^ 2) = entG (u ^ 2) := by have h : (fun x => η x * u x) ^ 2 = fun x => (η + η) x * (u ^ 2) x := funext fun x => (by simp only [Pi.pow_apply, AddChar.add_apply]; ring); rw [h, entG_mul_char]
private lemma four_pt_full_circle_squaring {G : Type} [AddCommGroup G] [Fintype G] (e : Fin 4 ≃ G) (eC : Fin 4 ≃ AddChar G ℂ) (η1 η2 : AddChar G ℂ) (he0 : ∀ k : Fin 4, eC 0 (e k) = 1) (he2 : eC 2 (e 0) = 1 ∧ eC 2 (e 1) = -1 ∧ eC 2 (e 2) = 1 ∧ eC 2 (e 3) = -1) (hη1 : η1 (e 0) = 1 ∧ η1 (e 2) = -1 ∧ η1 (e 3) = -(η1 (e 1)) ∧ ‖η1 (e 1)‖ = 1) (hη2 : η2 (e 0) = 1 ∧ η2 (e 1) = -1 ∧ η2 (e 2) = 1 ∧ η2 (e 3) = -1) (hflow : ∀ φ : G → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ π) → deriv (fun s : ℝ => entG (expI ∘ (s • φ))) 1 ≤ 2 * entG (expI ∘ φ)) (u : G → ℂ) (hu1 : ∀ x, ‖u x‖ = 1) : entG (u ^ 2) ≤ 4 * entG u := by
  have hcardG : Fintype.card G = 4 := (by simpa using Fintype.card_congr e.symm); have hcardC : Fintype.card (AddChar G ℂ) = 4 := (by simpa using Fintype.card_congr eC.symm); have hsq_le_2log2 : ∀ v : G → ℂ, (∀ x, ‖v x‖ = 1) → entG (v ^ 2) ≤ 2 * log 2 := fun v hv => by
    have h := entG_le_log_card_dual (v ^ 2) (fun x => by simp [Pi.pow_apply, hv x]); rw [hcardC] at h; rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, log_pow] at h; push_cast at h; linarith
  have hstep_norm : ∀ v : G → ℂ, (∀ x, ‖v x‖ = 1) → (∃ a b c m β : ℝ, 0 ≤ a ∧ a ≤ π ∧ 0 ≤ b ∧ b ≤ π ∧ 0 ≤ c ∧ c ≤ π / 2 ∧ (a ≤ π / 2 ∨ b ≤ π / 2) ∧
        |β| = b ∧ |m| = c ∧ v (e 0) = expI (-(a / 2)) ∧ v (e 2) = expI (a / 2) ∧
        v (e 1) = expI (m - β / 2) ∧ v (e 3) = expI (m + β / 2)) → entG (v ^ 2) ≤ 4 * entG v := fun v hv ⟨a, b, c, m, β, ha0, ha1, hb0, hb1, hc0, hc1, hmin, hβ, hm, hv0, hv2, hv1, hv3⟩ => by
    by_cases hgt : π / 2 < a ∨ π / 2 < b ∨ π / 2 < (a + b) / 2 + c
    · have hsumC : entG v = negMulLog (‖fG v (eC 0)‖ ^ 2) + negMulLog (‖fG v (eC 2)‖ ^ 2) + negMulLog (‖fG v (eC 1)‖ ^ 2) + negMulLog (‖fG v (eC 3)‖ ^ 2) := by
        unfold entG; rw [← Equiv.sum_comp eC, Fin.sum_univ_four]; ring
      have hparse : ‖fG v (eC 0)‖ ^ 2 + ‖fG v (eC 2)‖ ^ 2 + ‖fG v (eC 1)‖ ^ 2 + ‖fG v (eC 3)‖ ^ 2 = 1 := by have hp := addChar_parseval v; simp_rw [hv, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hp; rw [inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne', ← Equiv.sum_comp eC, Fin.sum_univ_four] at hp; linarith
      have hnsq : ∀ z : ℂ, ‖(4 : ℂ)⁻¹ * z‖ ^ 2 = (z.re ^ 2 + z.im ^ 2) / 16 := fun z => (by rw [norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring); have hexp_im : ∀ θ : ℝ, (expI θ).im = Real.sin θ := fun θ => (by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]); have hcos_abs : ∀ x : ℝ, Real.cos (|x| / 2) = Real.cos (x / 2) := fun x => by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, neg_div, Real.cos_neg]
      have hcos_abs1 : Real.cos c = Real.cos m := by
        rw [← hm]; rcases le_or_gt 0 m with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.cos_neg]
      have heven_f : ∀ s : ℝ, (s = 1 ∨ s = -1) → ((Real.cos (-(a / 2)) + Real.cos (a / 2) + s * (Real.cos (m - β / 2) + Real.cos (m + β / 2))) ^ 2 + (Real.sin (-(a / 2)) + Real.sin (a / 2) + s * (Real.sin (m - β / 2) + Real.sin (m + β / 2))) ^ 2) / 16 = ((Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2) / 2 + s * Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 2 := fun s hs => by
        rw [Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, hcos_abs1, ← hβ, hcos_abs β]; have hsq := Real.sin_sq_add_cos_sq m
        rcases hs with rfl | rfl <;> linear_combination (Real.cos (β / 2) ^ 2 / 4) * hsq
      have hp0_eq : ‖fG v (eC 0)‖ ^ 2 = ((Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2) / 2 + Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 2 := by unfold fG; rw [hcardG, Nat.cast_ofNat, ← Equiv.sum_comp e, Fin.sum_univ_four, hnsq]; simp only [he0, star_one, mul_one, hv0, hv1, hv2, hv3, Complex.add_re, Complex.add_im, expI_re, hexp_im]; have h := heven_f 1 (Or.inl rfl); convert h using 2 <;> ring
      have hp2_eq : ‖fG v (eC 2)‖ ^ 2 = ((Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2) / 2 - Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c) / 2 := by
        unfold fG; rw [hcardG, Nat.cast_ofNat, ← Equiv.sum_comp e, Fin.sum_univ_four, hnsq]; simp only [he2.1, he2.2.1, he2.2.2.1, he2.2.2.2, star_one, star_neg, mul_one, mul_neg, hv0, hv1, hv2, hv3, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, expI_re, hexp_im]; have h := heven_f (-1) (Or.inr rfl); convert h using 2 <;> ring
      have h13 : ‖fG v (eC 1)‖ ^ 2 + ‖fG v (eC 3)‖ ^ 2 = (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) / 2 := (by rw [hp0_eq, hp2_eq] at hparse; linarith [Real.sin_sq_add_cos_sq (a / 2), Real.sin_sq_add_cos_sq (b / 2)]); have hbd := four_pt_full_circle_bound ha0 ha1 hb0 hb1 hc0 hc1 hmin rfl rfl hp0_eq hp2_eq (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) h13 hgt; rw [hsumC]; exact (hsq_le_2log2 v hv).trans hbd
    · push Not at hgt; rcases hgt with ⟨ha_half, hb_half, hsum_half⟩
      let θ : G → ℝ := fun x => match e.symm x with | 0 => -(a / 2) | 1 => m - β / 2 | 2 => a / 2 | 3 => m + β / 2
      have hθ_eq : ∀ x, v x = expI (θ x) := fun x => by generalize hk : e.symm x = k; have hx : x = e k := (by rw [← hk, e.apply_symm_apply]); rw [hx]; dsimp [θ]; rw [e.symm_apply_apply]; fin_cases k <;> assumption
      let lo := min (-(a / 2)) (m - b / 2); let ψ : G → ℝ := fun x => θ x - lo; have hψ_range : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ π / 2 := fun x => by
        have hβ_le : -b ≤ β ∧ β ≤ b := abs_le.mp (hβ.le); have hm_le : -c ≤ m ∧ m ≤ c := abs_le.mp (hm.le); have hθ_lo : lo ≤ θ x := by dsimp [θ, lo]; generalize e.symm x = k; fin_cases k <;> [exact min_le_left _ _; exact le_trans (min_le_right _ _) (by linarith); exact le_trans (min_le_left _ _) (by linarith); exact le_trans (min_le_right _ _) (by linarith)]
        have hθ_hi : θ x - lo ≤ π / 2 := by dsimp [θ, lo]; generalize e.symm x = k; rcases le_total (-(a / 2)) (m - b / 2) with hlo | hlo <;> (first | rw [min_eq_left hlo] | rw [min_eq_right hlo]) <;> fin_cases k <;> linarith
        exact ⟨sub_nonneg.mpr hθ_lo, hθ_hi⟩
      have hv_eq : v = fun x => expI lo * (expI ∘ ψ) x := funext fun x => (by simp only [Function.comp_apply, ψ, ← expI_add, add_sub_cancel, hθ_eq x]); have hv_sq : v ^ 2 = fun x => expI lo ^ 2 * ((expI ∘ ψ) ^ 2) x := funext fun x => (by simp only [Pi.pow_apply, hv_eq]; ring); rw [hv_sq, entG_mul_const _ (by rw [norm_pow, expI_norm, one_pow]), hv_eq, entG_mul_const _ (expI_norm lo)]; exact flow_to_quarter_squaring hflow ψ hψ_range
  have hred_c : ∀ v : G → ℂ, (∀ x, ‖v x‖ = 1) → (∃ a b : ℝ, 0 ≤ a ∧ a ≤ π ∧ 0 ≤ b ∧ b ≤ π ∧ (a ≤ π / 2 ∨ b ≤ π / 2) ∧ ‖v (e 2) * star (v (e 0))‖ = 1 ∧ (v (e 2) * star (v (e 0))).arg = a ∧ |(v (e 3) * star (v (e 1))).arg| = b) → entG (v ^ 2) ≤ 4 * entG v := fun v hv ⟨a, b, ha0, ha1, hb0, hb1, hmin, _, harg0, harg1⟩ => by
    let c0 := expI (-(a / 2)) * star (v (e 0)); have hc0_n : ‖c0‖ = 1 := (by simp only [c0, norm_mul, expI_norm, norm_star, hv, one_mul]); let w : G → ℂ := fun x => c0 * v x; have hw1 : ∀ x, ‖w x‖ = 1 := fun x => by simp only [w, norm_mul, hc0_n, hv, one_mul]
    have hw_ent : entG (w ^ 2) = entG (v ^ 2) ∧ entG w = entG v := ⟨by rw [show w ^ 2 = fun x => c0 ^ 2 * (v ^ 2) x from funext fun x => by simp [w, Pi.pow_apply]; ring, entG_mul_const _ (by rw [norm_pow, hc0_n, one_pow])], entG_mul_const _ hc0_n v⟩; rw [← hw_ent.1, ← hw_ent.2]; have hw0 : w (e 0) = expI (-(a / 2)) := (by dsimp [w, c0]; rw [mul_assoc, Complex.conj_mul', hv, Complex.ofReal_one, one_pow, mul_one]); have hw2 : w (e 2) = expI (a / 2) := by
      have h1 : v (e 2) * star (v (e 0)) = expI a := (by rw [← harg0]; exact unit_eq_expI (by rw [norm_mul, norm_star, hv, hv, mul_one])); change expI (-(a / 2)) * star (v (e 0)) * v (e 2) = expI (a / 2); rw [show expI (-(a / 2)) * star (v (e 0)) * v (e 2) = expI (-(a / 2)) * (v (e 2) * star (v (e 0))) by ring, h1, ← expI_add]; congr 1; ring
    set β := (v (e 3) * star (v (e 1))).arg; have hw31 : w (e 3) * star (w (e 1)) = expI β := by have h1 : w (e 3) * star (w (e 1)) = v (e 3) * star (v (e 1)) := (by change c0 * v (e 3) * star (c0 * v (e 1)) = v (e 3) * star (v (e 1)); rw [star_mul', show c0 * v (e 3) * (star c0 * star (v (e 1))) = (c0 * star c0) * (v (e 3) * star (v (e 1))) by ring, Complex.star_def, Complex.mul_conj', hc0_n]; simp); rw [h1]; exact unit_eq_expI (by rw [norm_mul, norm_star, hv, hv, mul_one])
    let m0 := (w (e 1) * expI (β / 2)).arg; have hw1_eq : w (e 1) = expI (m0 - β / 2) := by
      have h1 : w (e 1) * expI (β / 2) = expI m0 := unit_eq_expI (by rw [norm_mul, hw1, expI_norm, mul_one])
      calc w (e 1) = (w (e 1) * expI (β / 2)) * expI (-(β / 2)) := by rw [mul_assoc, ← expI_add, add_neg_cancel, show expI 0 = 1 by simp [expI], mul_one]
        _ = expI m0 * expI (-(β / 2)) := by rw [h1]
        _ = expI (m0 - β / 2) := by rw [← expI_add, sub_eq_add_neg]
    have hw3_eq : w (e 3) = expI (m0 + β / 2) := by
      calc w (e 3) = (w (e 3) * star (w (e 1))) * w (e 1) := by rw [mul_assoc, Complex.star_def, Complex.conj_mul', hw1]; simp
        _ = expI β * expI (m0 - β / 2) := by rw [hw31, hw1_eq]
        _ = expI (m0 + β / 2) := by rw [← expI_add]; congr 1; ring
    by_cases hm_le : |m0| ≤ π / 2
    · exact hstep_norm w hw1 ⟨a, b, |m0|, m0, β, ha0, ha1, hb0, hb1, abs_nonneg _, hm_le, hmin, harg1, rfl, hw0, hw2, hw1_eq, hw3_eq⟩
    · push Not at hm_le; let w' : G → ℂ := fun x => η2 x * w x
      have hw'_n : ∀ x, ‖w' x‖ = 1 := fun x => by dsimp [w']; rw [norm_mul, hw1, mul_one]; have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm; rw [hx]; generalize e.symm x = k; fin_cases k <;> simp [hη2.1, hη2.2.1, hη2.2.2.1, hη2.2.2.2]
      rw [← entG_mul_char η2 w, ← entG_mul_char_sq η2 w]; have hneg_exp : ∀ θ : ℝ, -expI θ = expI (θ - π) ∧ -expI θ = expI (θ + π) := fun θ => by have hpi : expI π = -1 := (by unfold expI; rw [mul_comm]; exact Complex.exp_pi_mul_I); have hnpi : expI (-π) = -1 := (by rw [expI_neg, hpi, star_neg, star_one]); exact ⟨by rw [sub_eq_add_neg, expI_add, hnpi]; ring, by rw [expI_add, hpi]; ring⟩
      rcases le_or_gt 0 m0 with hm0 | hm0
      · have hm0_gt : π / 2 < m0 := by rwa [abs_of_nonneg hm0] at hm_le
        have hm'_le : |m0 - π| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith [Complex.arg_le_pi (w (e 1) * expI (β / 2))]⟩; exact hstep_norm w' hw'_n ⟨a, b, |m0 - π|, m0 - π, β, ha0, ha1, hb0, hb1, abs_nonneg _, hm'_le, hmin, harg1, rfl, by simp [w', hη2.1, hw0], by simp [w', hη2.2.2.1, hw2], by simp [w', hη2.2.1, hw1_eq]; rw [(hneg_exp _).1]; congr 1; ring, by simp [w', hη2.2.2.2, hw3_eq]; rw [(hneg_exp _).1]; congr 1; ring⟩
      · have hm0_lt : m0 < -(π / 2) := by rw [abs_of_neg hm0] at hm_le; linarith
        have hm'_le : |m0 + π| ≤ π / 2 := abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg (w (e 1) * expI (β / 2))], by linarith⟩; exact hstep_norm w' hw'_n ⟨a, b, |m0 + π|, m0 + π, β, ha0, ha1, hb0, hb1, abs_nonneg _, hm'_le, hmin, harg1, rfl, by simp [w', hη2.1, hw0], by simp [w', hη2.2.2.1, hw2], by simp [w', hη2.2.1, hw1_eq]; rw [(hneg_exp _).2]; congr 1; ring, by simp [w', hη2.2.2.2, hw3_eq]; rw [(hneg_exp _).2]; congr 1; ring⟩
  have hred_ab : ∀ v : G → ℂ, (∀ x, ‖v x‖ = 1) → (|(v (e 2) * star (v (e 0))).arg| ≤ π / 2 ∨ |(v (e 3) * star (v (e 1))).arg| ≤ π / 2) → entG (v ^ 2) ≤ 4 * entG v := fun v hv hmin => by
    set α := (v (e 2) * star (v (e 0))).arg; set β := (v (e 3) * star (v (e 1))).arg
    rcases le_or_gt 0 α with hα0 | hα_neg
    · exact hred_c v hv ⟨α, |β|, hα0, Complex.arg_le_pi _, abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, by rwa [abs_of_nonneg hα0] at hmin, by rw [norm_mul, norm_star, hv, hv, mul_one], rfl, rfl⟩
    · let vc : G → ℂ := fun x => star (v x)
      have hvc_n : ∀ x, ‖vc x‖ = 1 := fun x => (by simp only [vc, norm_star, hv]); have hsq_c : (fun x => star ((v ^ 2) x)) = vc ^ 2 := funext fun x => (by simp [vc, Pi.pow_apply, star_pow]); rw [← entG_conj v, ← entG_conj (v ^ 2), hsq_c]; have harg_c : ∀ z : ℂ, ‖z‖ = 1 → z.arg < 0 → (star z).arg = -z.arg := fun z _ hlt => by rw [Complex.star_def, Complex.arg_conj]; rw [if_neg]; intro hpi; linarith [Real.pi_pos]
      have harg_abs_c : ∀ z : ℂ, |(star z).arg| = |z.arg| := fun z => by
        rw [Complex.star_def, Complex.arg_conj]; split_ifs with hpi
        · rw [hpi, abs_of_pos Real.pi_pos]
        · rw [abs_neg]
      have hz0 : vc (e 2) * star (vc (e 0)) = star (v (e 2) * star (v (e 0))) := (by simp only [vc, star_mul', star_star]); have hz1 : vc (e 3) * star (vc (e 1)) = star (v (e 3) * star (v (e 1))) := (by simp only [vc, star_mul', star_star]); have harg0' : (vc (e 2) * star (vc (e 0))).arg = -α := (by rw [hz0]; exact harg_c _ (by rw [norm_mul, norm_star, hv, hv, mul_one]) hα_neg); have harg1' : |(vc (e 3) * star (vc (e 1))).arg| = |β| := by rw [hz1]; exact harg_abs_c _
      exact hred_c vc hvc_n ⟨-α, |β|, by linarith, by linarith [Complex.neg_pi_lt_arg (v (e 2) * star (v (e 0)))], abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, by rw [abs_of_neg hα_neg] at hmin; exact hmin, by rw [norm_mul, hvc_n, norm_star, hvc_n, mul_one], harg0', harg1'⟩
  by_cases hmin : |(u (e 2) * star (u (e 0))).arg| ≤ π / 2 ∨ |(u (e 3) * star (u (e 1))).arg| ≤ π / 2
  · exact hred_ab u hu1 hmin
  · push Not at hmin; let u' : G → ℂ := fun x => η1 x * u x
    have hu'_n : ∀ x, ‖u' x‖ = 1 := fun x => by dsimp [u']; rw [norm_mul, hu1, mul_one]; have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm; rw [hx]; generalize e.symm x = k; fin_cases k <;> simp [hη1.1, hη1.2.1, hη1.2.2.1, hη1.2.2.2]
    rw [← entG_mul_char η1 u, ← entG_mul_char_sq η1 u]; have harg_neg : ∀ z : ℂ, ‖z‖ = 1 → π / 2 < |z.arg| → |(-z).arg| ≤ π / 2 := fun z hz hgt => by
      have hz_eq : z = expI z.arg := unit_eq_expI hz; have hneg_exp : ∀ θ : ℝ, -expI θ = expI (θ - π) ∧ -expI θ = expI (θ + π) := fun θ => by have hpi : expI π = -1 := (by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp); have hnpi : expI (-π) = -1 := (by rw [expI_neg, hpi, star_neg, star_one]); exact ⟨by rw [sub_eq_add_neg, expI_add, hnpi]; ring, by rw [expI_add, hpi]; ring⟩
      have harg_expI : ∀ θ : ℝ, -π < θ → θ ≤ π → (expI θ).arg = θ := fun θ h1 h2 => by unfold expI; rw [mul_comm, Complex.exp_mul_I]; exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩
      rcases lt_or_ge 0 z.arg with hp | hnp
      · have h1 : (-z).arg = z.arg - π := by (conv_lhs => rw [hz_eq, (hneg_exp z.arg).1]); exact harg_expI (z.arg - π) (by linarith) (by linarith [Complex.arg_le_pi z])
        rw [abs_of_pos hp] at hgt; rw [h1]; exact abs_le.mpr ⟨by linarith, by linarith [Complex.arg_le_pi z]⟩
      · have h1 : (-z).arg = z.arg + π := by (conv_lhs => rw [hz_eq, (hneg_exp z.arg).2]); exact harg_expI (z.arg + π) (by linarith [Complex.neg_pi_lt_arg z]) (by linarith)
        rw [abs_of_nonpos hnp] at hgt; rw [h1]; exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hratio0 : u' (e 2) * star (u' (e 0)) = -(u (e 2) * star (u (e 0))) := (by dsimp [u']; rw [hη1.1, hη1.2.1]; simp); exact hred_ab u' hu'_n (Or.inl (by rw [hratio0]; exact harg_neg _ (by rw [norm_mul, norm_star, hu1, hu1, mul_one]) hmin.1))
private theorem zmod4_full_circle_squaring (u : ZMod 4 → ℂ) (hu1 : ∀ x, ‖u x‖ = 1) : entG (u ^ 2) ≤ 4 * entG u := by
  let e : Fin 4 ≃ ZMod 4 := { toFun := fun k => (k.1 : ZMod 4), invFun := fun x => ⟨x.val, x.val_lt⟩, left_inv := fun k => by fin_cases k <;> rfl, right_inv := fun x => by fin_cases x <;> rfl }
  have hval : (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧ (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := (by decide); refine four_pt_full_circle_squaring e zmod4CharEquiv (zmod4Char 1) (zmod4Char 2)
    (fun k => by fin_cases k <;> simp [zmod4CharEquiv, zmod4Char, e])
    ⟨by simp [zmod4CharEquiv, zmod4Char, e], by simp [zmod4CharEquiv, zmod4Char, e, hval, Complex.I_sq], by simp [zmod4CharEquiv, zmod4Char, e, hval, show (Complex.I : ℂ) ^ 4 = 1 by norm_num], by simp [zmod4CharEquiv, zmod4Char, e, hval, show (Complex.I : ℂ) ^ 6 = -1 by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Complex.I_sq]; norm_num]⟩
    ⟨by simp [zmod4Char, e], by simp [zmod4Char, e, hval, Complex.I_sq], by simp [zmod4Char, e, hval, show (Complex.I : ℂ) ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring], by simp [zmod4Char, e, hval]⟩
    ⟨by simp [zmod4Char, e], by simp [zmod4Char, e, hval, Complex.I_sq], by simp [zmod4Char, e, hval, show (Complex.I : ℂ) ^ 4 = 1 by norm_num], by simp [zmod4Char, e, hval, show (Complex.I : ℂ) ^ 6 = -1 by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Complex.I_sq]; norm_num]⟩
    thm1_zmod4_flow u hu1
private def eB2 : (Fin 2 → ZMod 2) ≃ (Fin 2 → Bool) :=
  { toFun := fun x i => decide (x i = 1)
    invFun := fun y i => if y i then 1 else 0
    left_inv := fun x => by ext i; dsimp; have h : ∀ a : ZMod 2, (if decide (a = 1) then (1 : ZMod 2) else 0) = a := (by decide); exact h (x i)
    right_inv := fun y => by ext i; dsimp; have h : ∀ b : Bool, decide ((if b then (1 : ZMod 2) else 0) = 1) = b := (by decide); exact h (y i) }
private noncomputable def omega2Char (U : Finset (Fin 2)) : AddChar (Fin 2 → ZMod 2) ℂ :=
  { toFun := fun x => (chi U (eB2 x) : ℂ)
    map_zero_eq_one' := by simp [chi, eB2, sgn]
    map_add_eq_mul' := fun x y => by
      rw [← Complex.ofReal_mul]; congr 1
      have hxor : eB2 (x + y) = eB2 x ∆ eB2 y := by
        ext i; simp only [eB2, Equiv.coe_fn_mk, Pi.add_apply, Pi.symmDiff_apply]
        have h : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ∆ decide (b = 1)) := by decide
        exact h (x i) (y i)
      rw [hxor, chi_symmDiff] }
private noncomputable def omega2CharEquiv : Finset (Fin 2) ≃ AddChar (Fin 2 → ZMod 2) ℂ :=
  { toFun := omega2Char
    invFun := fun χ => Finset.univ.filter fun i : Fin 2 => χ (Pi.single i 1) = -1
    left_inv := fun U => by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, omega2Char, AddChar.coe_mk]
      have hchi : chi U (eB2 (Pi.single i 1)) = if i ∈ U then -1 else 1 := by
        unfold chi; by_cases hi : i ∈ U
        · rw [if_pos hi, ← Finset.mul_prod_erase U _ hi]
          have h1 : sgn (eB2 (Pi.single i 1) i) = -1 := by simp [eB2, sgn]
          have h2 : ∏ j ∈ U.erase i, sgn (eB2 (Pi.single i 1) j) = 1 := Finset.prod_eq_one fun j hj => by simp [eB2, sgn, Finset.ne_of_mem_erase hj]
          rw [h1, h2, mul_one]
        · rw [if_neg hi]; exact Finset.prod_eq_one fun j hj => by simp [eB2, sgn, ne_of_mem_of_not_mem hj hi]
      rw [hchi]; by_cases hi : i ∈ U <;> simp [hi]; norm_num
    right_inv := fun χ => by
      have hpm : ∀ i : Fin 2, χ (Pi.single i 1) = 1 ∨ χ (Pi.single i 1) = -1 := fun i => by
        have h2 : χ (Pi.single i 1) ^ 2 = 1 := by
          have h := χ.map_nsmul_eq_pow 2 (Pi.single (M := fun _ : Fin 2 => ZMod 2) i (1 : ZMod 2))
          have hz : (2 : ℕ) • Pi.single (M := fun _ : Fin 2 => ZMod 2) i (1 : ZMod 2) = 0 := by
            ext j; by_cases hj : j = i
            · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply]; decide
            · simp [hj]
          rw [hz, AddChar.map_zero_eq_one] at h; exact h.symm
        exact sq_eq_one_iff.mp h2
      ext x
      have hx : x = (x 0).val • Pi.single 0 1 + (x 1).val • Pi.single 1 1 := by
        ext i; fin_cases i
        · have h : ∀ a b : ZMod 2, a = (a.val • Pi.single (M := fun _ : Fin 2 => ZMod 2) 0 1 + b.val • Pi.single (M := fun _ : Fin 2 => ZMod 2) 1 1) 0 := by decide
          exact h (x 0) (x 1)
        · have h : ∀ a b : ZMod 2, b = (a.val • Pi.single (M := fun _ : Fin 2 => ZMod 2) 0 1 + b.val • Pi.single (M := fun _ : Fin 2 => ZMod 2) 1 1) 1 := by decide
          exact h (x 0) (x 1)
      conv_rhs => rw [hx]
      rw [AddChar.map_add_eq_mul, χ.map_nsmul_eq_pow, χ.map_nsmul_eq_pow]
      change (chi (Finset.univ.filter fun i : Fin 2 => χ (Pi.single i 1) = -1) (eB2 x) : ℂ) = _
      rw [show chi (Finset.univ.filter fun i : Fin 2 => χ (Pi.single i 1) = -1) (eB2 x) = ∏ i : Fin 2, if χ (Pi.single i 1) = -1 then sgn (eB2 x i) else 1 by unfold chi; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]]
      rw [Fin.prod_univ_two, Complex.ofReal_mul]
      have hpm_val : ∀ (c : ℂ) (a : ZMod 2), (c = 1 ∨ c = -1) → ((if c = -1 then sgn (decide (a = 1)) else 1 : ℝ) : ℂ) = c ^ a.val := fun c a hc => by
        have h2 : a = 0 ∨ a = 1 := by revert a; decide
        rcases hc with rfl | rfl
        · norm_num
        · rcases h2 with rfl | rfl <;> norm_num [sgn, show (0 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]
      dsimp only [eB2, Equiv.coe_fn_mk]; rw [hpm_val _ _ (hpm 0), hpm_val _ _ (hpm 1)] }
private theorem omega2_group_flow (φ : (Fin 2 → ZMod 2) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) : deriv (fun s : ℝ => entG (expI ∘ (s • φ))) 1 ≤ 2 * entG (expI ∘ φ) := by
  have heq : ∀ s : ℝ, entG (expI ∘ (s • φ)) = ∑ U : Finset (Fin 2), negMulLog (fCube s (φ ∘ eB2.symm) U) := fun s => by
    unfold entG; rw [← Equiv.sum_comp omega2CharEquiv]; refine Finset.sum_congr rfl fun U _ => ?_; congr 1; unfold fG fCube; congr 2; rw [show (Fintype.card (Fin 2 → ZMod 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ ^ 2 by norm_num]; congr 1; rw [← Equiv.sum_comp eB2.symm]; refine Finset.sum_congr rfl fun y _ => ?_; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, omega2CharEquiv, Equiv.coe_fn_mk, omega2Char, AddChar.coe_mk, eB2.apply_symm_apply, Complex.star_def, Complex.conj_ofReal]
  have hmix := thm1_omega2_mixture 1 (fun _ => 1) (fun _ => φ ∘ eB2.symm) (fun _ => zero_le_one) (by simp) (fun _ y => hφ (eB2.symm y)); simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hmix; have hfn : (fun s : ℝ => entG (expI ∘ (s • φ))) = fun s => ∑ U : Finset (Fin 2), negMulLog (fCube s (φ ∘ eB2.symm) U) := funext heq
  rw [hfn, show entG (expI ∘ φ) = ∑ U : Finset (Fin 2), negMulLog (fCube 1 (φ ∘ eB2.symm) U) by simpa only [one_smul] using heq 1]; have hsup1 : Finset.univ.sup' (by simp) (fCube 1 (φ ∘ eB2.symm)) ≤ 1 := Finset.sup'_le _ _ fun U _ => by
    obtain ⟨_, _, _, hsum1, _⟩ := omega2_four_linear (φ ∘ eB2.symm) (fun y => hφ (eB2.symm y)); conv_rhs => rw [← hsum1]
    exact Finset.single_le_sum (f := fun V => fCube 1 (φ ∘ eB2.symm) V) (fun _ _ => sq_nonneg _) (Finset.mem_univ U)
  have he1 : exp (-1) ≤ 1 := (by rw [exp_neg]; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_one_gt_d9])); nlinarith
private theorem omega2_group_full_circle_squaring (u : (Fin 2 → ZMod 2) → ℂ) (hu1 : ∀ x, ‖u x‖ = 1) : entG (u ^ 2) ≤ 4 * entG u := by
  let e : Fin 4 ≃ (Fin 2 → ZMod 2) :=
    { toFun := fun k => match k with | 0 => fun _ => 0 | 1 => fun i => if i = 0 then 0 else 1 | 2 => fun i => if i = 0 then 1 else 0 | 3 => fun _ => 1
      invFun := fun x => if x 0 = 0 then (if x 1 = 0 then 0 else 1) else (if x 1 = 0 then 2 else 3)
      left_inv := fun k => by fin_cases k <;> decide
      right_inv := fun x => by
        have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        rcases h2 (x 0) with h0 | h0 <;> rcases h2 (x 1) with h1 | h1 <;> (ext i; fin_cases i <;> simp [h0, h1]) }
  let eU : Fin 4 ≃ Finset (Fin 2) :=
    { toFun := fun k => match k with | 0 => ∅ | 1 => {0} | 2 => {1} | 3 => {0, 1}
      invFun := fun U => if (0 : Fin 2) ∈ U then (if (1 : Fin 2) ∈ U then 3 else 1) else (if (1 : Fin 2) ∈ U then 2 else 0)
      left_inv := fun k => by fin_cases k <;> decide
      right_inv := fun U => by ext i; fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U <;> simp [h0, h1] }
  refine four_pt_full_circle_squaring e (eU.trans omega2CharEquiv) (omega2Char {0}) (omega2Char {1})
    (fun k => by fin_cases k <;> simp [eU, omega2CharEquiv, omega2Char, e, chi, eB2, sgn])
    ⟨by simp [eU, omega2CharEquiv, omega2Char, e, chi, eB2, sgn], by simp [eU, omega2CharEquiv, omega2Char, e, chi, eB2, sgn], by simp [eU, omega2CharEquiv, omega2Char, e, chi, eB2, sgn], by simp [eU, omega2CharEquiv, omega2Char, e, chi, eB2, sgn]⟩
    ⟨by simp [omega2Char, e, chi, eB2, sgn], by simp [omega2Char, e, chi, eB2, sgn], by simp [omega2Char, e, chi, eB2, sgn], by simp [omega2Char, e, chi, eB2, sgn]⟩
    ⟨by simp [omega2Char, e, chi, eB2, sgn], by simp [omega2Char, e, chi, eB2, sgn], by simp [omega2Char, e, chi, eB2, sgn], by simp [omega2Char, e, chi, eB2, sgn]⟩
    omega2_group_flow u hu1
private lemma abelian_card4_classify (G : Type) [AddCommGroup G] [Fintype G] (h4 : Fintype.card G = 4) : Nonempty (G ≃+ ZMod 4) ∨ Nonempty (G ≃+ (Fin 2 → ZMod 2)) := by
  classical
  by_cases hex : ∃ g : G, g + g ≠ 0
  · left; obtain ⟨g, hg2⟩ := hex
    have hg1 : g ≠ 0 := fun h => hg2 (by simp [h]); have hg3 : g + g + g ≠ 0 := by
      intro h3; have hne_sub : ({0, g, g + g} : Finset G).card < (Finset.univ : Finset G).card := (by rw [Finset.card_univ, h4]; exact (Finset.card_insert_le _ _).trans_lt (by have := Finset.card_insert_le g ({g + g} : Finset G); simp at this; omega)); obtain ⟨h, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hne_sub; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh; have h6 : ({0, g, g + g, h, h + g, h + (g + g)} : Finset G).card = 6 := by
        have d1 : (0 : G) ≠ g := hg1.symm; have d2 : (0 : G) ≠ g + g := hg2.symm; have d3 : g ≠ g + g := fun e => hg1 (add_left_cancel (a := g) (by rw [add_zero]; exact e.symm)); have d4 : h ≠ 0 := hh.1; have d5 : h ≠ g := hh.2.1; have d6 : h ≠ g + g := hh.2.2; have d7 : h + g ≠ 0 := fun e => d6 (by have h' : h + g = g + g + g := (by rw [e, h3]); exact add_right_cancel (b := g) h'); have d8 : h + g ≠ g := fun e => d4 (add_right_cancel (b := g) (by rw [zero_add]; exact e))
        have d9 : h + g ≠ g + g := fun e => d5 (add_right_cancel e); have d10 : h + g ≠ h := fun e => hg1 (add_left_cancel (a := h) (by rw [add_zero]; exact e)); have d11 : h + (g + g) ≠ 0 := fun e => d5 (by have h' : h + (g + g) = g + (g + g) := (by rw [e, ← add_assoc, h3]); exact add_right_cancel h')
        have d12 : h + (g + g) ≠ g := fun e => d6 (by
          have h1 : h = g + g := by rw [← add_zero h, ← h3]; calc h + (g + g + g) = h + (g + g) + g := by abel
            _ = g + g := by rw [e]
          exact h1)
        have d13 : h + (g + g) ≠ g + g := fun e => d4 (add_right_cancel (b := g + g) (by rw [zero_add]; exact e)); have d14 : h + (g + g) ≠ h := fun e => hg2 (add_left_cancel (a := h) (by rw [add_zero]; exact e)); have d15 : h + (g + g) ≠ h + g := fun e => hg1 (add_left_cancel (a := h + g) (by rw [add_zero, add_assoc]; exact e))
        simp [Finset.card_insert_of_notMem, d1, d2, d3, Ne.symm d4, Ne.symm d5, Ne.symm d6, Ne.symm d7, Ne.symm d8, Ne.symm d9, Ne.symm d10, Ne.symm d11, Ne.symm d12, Ne.symm d13, Ne.symm d14, Ne.symm d15]
      have hle : ({0, g, g + g, h, h + g, h + (g + g)} : Finset G).card ≤ Fintype.card G := Finset.card_le_univ _; omega
    have h4g : g + g + g + g = 0 := by
      have hcardS : ({0, g, g + g, g + g + g} : Finset G).card = 4 := by
        have d1 : (0 : G) ≠ g := hg1.symm; have d2 : (0 : G) ≠ g + g := hg2.symm; have d3 : (0 : G) ≠ g + g + g := hg3.symm; have d4 : g ≠ g + g := fun e => hg1 (add_left_cancel (a := g) (by rw [add_zero]; exact e.symm)); have d5 : g ≠ g + g + g := fun e => hg2 (add_left_cancel (a := g) (by rw [add_zero, ← add_assoc]; exact e.symm)); have d6 : g + g ≠ g + g + g := fun e => hg1 (add_left_cancel (a := g + g) (by rw [add_zero]; exact e.symm))
        simp [Finset.card_insert_of_notMem, d1, d2, d3, d4, d5, d6]
      have huniv : ({0, g, g + g, g + g + g} : Finset G) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hcardS, h4]); have hmem : g + g + g + g ∈ ({0, g, g + g, g + g + g} : Finset G) := (by rw [huniv]; exact Finset.mem_univ _); simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact h
      · exact (hg3 (add_right_cancel (b := g) (by rw [zero_add]; exact h))).elim
      · exact (hg2 (add_right_cancel (b := g + g) (by rw [zero_add, ← add_assoc]; exact h))).elim
      · exact (hg1 (add_right_cancel (b := g + g + g) (by rw [zero_add]; exact (by rw [add_comm] at h; exact h)))).elim
    let f : ZMod 4 →+ G :=
      { toFun := fun k => k.val • g
        map_zero' := by simp
        map_add' := fun a b => by
          rw [ZMod.val_add, ← add_nsmul]
          have hmod : ∀ m : ℕ, (m % 4) • g = m • g := fun m => by
            conv_rhs => rw [← Nat.div_add_mod m 4, add_nsmul, mul_nsmul]
            have h4sm : (4 : ℕ) • g = 0 := by simp [show (4 : ℕ) • g = g + g + g + g by module, h4g]
            rw [h4sm, smul_zero, zero_add]
          exact hmod (a.val + b.val) }
    have hinj : Function.Injective f := by
      have hf0 : f 0 = 0 := (by change (0 : ZMod 4).val • g = 0; simp); have hf1 : f 1 = g := (by change (1 : ZMod 4).val • g = g; rw [show (1 : ZMod 4).val = 1 by decide, one_nsmul]); have hf2 : f 2 = g + g := (by change (2 : ZMod 4).val • g = g + g; rw [show (2 : ZMod 4).val = 2 by decide, two_smul]); have hf3 : f 3 = g + g + g := by change (3 : ZMod 4).val • g = g + g + g; rw [show (3 : ZMod 4).val = 3 by decide]; module
      have h4z : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
      intro a b hab; rcases h4z a with rfl | rfl | rfl | rfl <;> rcases h4z b with rfl | rfl | rfl | rfl <;> try rfl
      all_goals
        exfalso; (try rw [hf0] at hab); (try rw [hf1] at hab); (try rw [hf2] at hab); (try rw [hf3] at hab); first
        | exact hg1 hab | exact hg1 hab.symm | exact hg2 hab | exact hg2 hab.symm | exact hg3 hab | exact hg3 hab.symm
        | exact hg1 (add_left_cancel (a := g) (by rw [add_zero]; exact hab.symm))
        | exact hg1 (add_left_cancel (a := g) (by rw [add_zero]; exact hab))
        | exact hg2 (add_left_cancel (a := g) (by rw [add_zero, ← add_assoc]; exact hab.symm))
        | exact hg2 (add_left_cancel (a := g) (by rw [add_zero, ← add_assoc]; exact hab))
        | exact hg1 (add_left_cancel (a := g + g) (by rw [add_zero]; exact hab.symm))
        | exact hg1 (add_left_cancel (a := g + g) (by rw [add_zero]; exact hab))
    exact ⟨(AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [h4]; decide⟩)).symm⟩
  · right; push Not at hex
    have h0_lt : ({0} : Finset G).card < (Finset.univ : Finset G).card := (by rw [Finset.card_univ, h4]; norm_num); obtain ⟨a, _, ha0⟩ := Finset.exists_mem_notMem_of_card_lt_card h0_lt; simp only [Finset.mem_singleton] at ha0; have h0a_lt : ({0, a} : Finset G).card < (Finset.univ : Finset G).card := by rw [Finset.card_univ, h4]; exact (Finset.card_insert_le _ _).trans_lt (by norm_num)
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card h0a_lt; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; have hab0 : a + b ≠ 0 := fun e => hb.2 (add_left_cancel (a := a) (by rw [hex a, e])); have h2z : ∀ k : ZMod 2, k = 0 ∨ k = 1 := (by decide); have hv0 : (0 : ZMod 2).val = 0 := (by decide); have hv1 : (1 : ZMod 2).val = 1 := (by decide); let f : (Fin 2 → ZMod 2) →+ G :=
      { toFun := fun v => (v 0).val • a + (v 1).val • b
        map_zero' := by simp
        map_add' := fun u v => by
          have h2m : ∀ (x y : ZMod 2) (z : G), (x + y).val • z = x.val • z + y.val • z := fun x y z => by
            rcases h2z x with rfl | rfl <;> rcases h2z y with rfl | rfl
            · simp [hv0]
            · simp [hv0, hv1]
            · simp [hv0, hv1]
            · rw [show (1 : ZMod 2) + 1 = 0 by decide, hv0, hv1, zero_nsmul, one_nsmul, hex z]
          simp only [Pi.add_apply, h2m]; abel }
    have hinj : Function.Injective f := fun u v huv => by
      have hba : b ≠ a := hb.2; have hba' : a ≠ b := hba.symm; have h1 : ∀ {x y : G}, x + b = y + b → x = y := fun e => add_right_cancel e; have h2 : ∀ {x y : G}, a + x = a + y → x = y := fun e => add_left_cancel e; change (u 0).val • a + (u 1).val • b = (v 0).val • a + (v 1).val • b at huv
      rcases h2z (u 0) with hu0 | hu0 <;> rcases h2z (u 1) with hu1 | hu1 <;> rcases h2z (v 0) with hv0' | hv0' <;> rcases h2z (v 1) with hv1' | hv1'
      all_goals
        first
        | (ext i; fin_cases i <;> simp [hu0, hu1, hv0', hv1']; done)
        | (exfalso; simp only [hu0, hu1, hv0', hv1', hv0, hv1, zero_nsmul, one_nsmul, zero_add, add_zero] at huv
           first
           | exact ha0 huv | exact ha0 huv.symm | exact hb.1 huv | exact hb.1 huv.symm
           | exact hab0 huv | exact hab0 huv.symm | exact hba huv | exact hba' huv
           | exact ha0 (h1 (by rw [zero_add]; exact huv.symm)) | exact ha0 (h1 (by rw [zero_add]; exact huv))
           | exact hb.1 (h2 (by rw [add_zero]; exact huv.symm)) | exact hb.1 (h2 (by rw [add_zero]; exact huv)))
    exact ⟨(AddEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [h4]; decide⟩)).symm⟩
private theorem thm1_card4 (G : Type) [AddCommGroup G] [Fintype G] (h4 : Fintype.card G = 4) : (∀ u : G → ℂ, (∀ x, ‖u x‖ = 1) → entG (u ^ 2) ≤ 4 * entG u) ∧ (∀ φ : G → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ π) → deriv (fun s : ℝ => entG (expI ∘ (s • φ))) 1 ≤ 2 * entG (expI ∘ φ)) := by
  rcases abelian_card4_classify G h4 with h | h
  · obtain ⟨e⟩ := h; refine ⟨fun u hu => ?_, fun φ hφ => ?_⟩
    · have h1 := zmod4_full_circle_squaring (u ∘ e.symm) fun x => hu (e.symm x); have heq1 : (u ∘ e.symm) ∘ e = u := funext fun x => (by simp); have heq2 : ((u ∘ e.symm) ^ 2) ∘ e = u ^ 2 := funext fun x => (by simp [Pi.pow_apply]); rw [← entG_addEquiv e (u ∘ e.symm), ← entG_addEquiv e ((u ∘ e.symm) ^ 2), heq1, heq2] at h1; exact h1
    · have h1 := thm1_zmod4_flow (φ ∘ e.symm) fun x => hφ (e.symm x); have hfn : (fun s : ℝ => entG (expI ∘ (s • (φ ∘ e.symm)))) = fun s => entG (expI ∘ (s • φ)) := funext fun s => (by rw [← entG_addEquiv e]; congr 1; ext x; simp); rw [hfn, ← entG_addEquiv e, show (expI ∘ (φ ∘ e.symm)) ∘ e = expI ∘ φ from funext fun x => by simp] at h1; exact h1
  · obtain ⟨e⟩ := h; refine ⟨fun u hu => ?_, fun φ hφ => ?_⟩
    · have h1 := omega2_group_full_circle_squaring (u ∘ e.symm) fun x => hu (e.symm x); have heq1 : (u ∘ e.symm) ∘ e = u := funext fun x => (by simp); have heq2 : ((u ∘ e.symm) ^ 2) ∘ e = u ^ 2 := funext fun x => (by simp [Pi.pow_apply]); rw [← entG_addEquiv e (u ∘ e.symm), ← entG_addEquiv e ((u ∘ e.symm) ^ 2), heq1, heq2] at h1; exact h1
    · have h1 := omega2_group_flow (φ ∘ e.symm) fun x => hφ (e.symm x); have hfn : (fun s : ℝ => entG (expI ∘ (s • (φ ∘ e.symm)))) = fun s => entG (expI ∘ (s • φ)) := funext fun s => (by rw [← entG_addEquiv e]; congr 1; ext x; simp); rw [hfn, ← entG_addEquiv e, show (expI ∘ (φ ∘ e.symm)) ∘ e = expI ∘ φ from funext fun x => by simp] at h1; exact h1
/-! ### Part 2: Theorem 2 (`OP1-4A` Exact Degree-Gap Identity & Global `ψ`-Concavity Master Bound; `OP1-4B` Exact Pointwise Inner-Product Law `(♡)` & `B_spade`) -/
private lemma op1_4a_U_sub {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) : let h z U := fh (fun x => a x * a (x ∆ z)) U; let c z U := h z U ^ 2
    avg (fun z => negMulLog (avg fun y => c (fun i => if i ∈ U then y i else z i) U) - negMulLog (c z U)) ≤
    (if U = ∅ then 0 else avg (c · U) * log 2) +
    (if 2 ≤ U.card then ((U.card : ℝ)⁻¹ * ∑ i0 ∈ U, ∑ j ∈ U.erase i0, avg (fun z => dPair (c z U) (c (fl (fl z i0) j) U))) else 0) := by
  intro h c; have h2n_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := (by positivity); by_cases hU0 : U = ∅
  · subst hU0; simp only [ite_true, Finset.card_empty, show ¬ (2 : ℕ) ≤ 0 by omega, ite_false, add_zero]; have hconst : ∀ z : Fin n → Bool, (avg fun y => c (fun i => if i ∈ (∅ : Finset (Fin n)) then y i else z i) ∅) = c z ∅ := fun z => (by simp [avg_const]); simp_rw [hconst, sub_self, avg_const]; exact le_rfl
  · rw [if_neg hU0]
    have hUpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0); have hsub_eval : ∀ (W : Finset (Fin n)), W ∈ Uᶜ.powerset → ∀ (T : Finset (Fin n)), T ∈ U.powerset → avg (fun y => c (fun i => if i ∈ U then y i else fsetToBool (W ∪ T) i) U) = (2 : ℝ)⁻¹ ^ U.card * ∑ S ∈ U.powerset, c (fsetToBool (W ∪ S)) U := fun W hW T hT => by
      unfold avg; rw [← Equiv.sum_comp fsetToBool, part_bij_U U (fun Z => c (fun i => if i ∈ U then fsetToBool Z i else fsetToBool (W ∪ T) i) U)]; have hpt : ∀ W' ∈ Uᶜ.powerset, ∀ S ∈ U.powerset, (fun i => if i ∈ U then fsetToBool (W' ∪ S) i else fsetToBool (W ∪ T) i) = fsetToBool (W ∪ S) := fun W' hW' S hS => by
        ext i; by_cases hi : i ∈ U
        · simp only [hi, ite_true, fsetToBool, Equiv.coe_fn_mk, Finset.mem_union]; have h1 : i ∉ W' := fun hm => (Finset.mem_compl.mp (Finset.mem_powerset.mp hW' hm)) hi; have h2 : i ∉ W := fun hm => (Finset.mem_compl.mp (Finset.mem_powerset.mp hW hm)) hi; simp [h1, h2]
        · simp only [hi, ite_false, fsetToBool, Equiv.coe_fn_mk, Finset.mem_union]; have h1 : i ∉ T := fun hm => hi (Finset.mem_powerset.mp hT hm); have h2 : i ∉ S := fun hm => hi (Finset.mem_powerset.mp hS hm); simp [h1, h2]
      have hsum_eq : ∑ W' ∈ Uᶜ.powerset, ∑ S ∈ U.powerset, c (fun i => if i ∈ U then fsetToBool (W' ∪ S) i else fsetToBool (W ∪ T) i) U = ((Uᶜ.powerset.card : ℝ)) * ∑ S ∈ U.powerset, c (fsetToBool (W ∪ S)) U := by
        rw [Finset.sum_congr rfl fun W' hW' => Finset.sum_congr rfl fun S hS => by rw [hpt W' hW' S hS], Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq, Finset.card_powerset, Finset.card_compl, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; have hle : U.card ≤ n := (by simpa using Finset.card_le_univ U); have h2u : (2 : ℝ) ^ U.card ≠ 0 := (by positivity); have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [← mul_assoc, inv_pow, inv_pow, show ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (n - U.card) = ((2 : ℝ) ^ U.card)⁻¹ by
        rw [inv_mul_eq_iff_eq_mul₀ h2n, eq_mul_inv_iff_mul_eq₀ h2u, ← pow_add, Nat.sub_add_cancel hle]]
    have hpivot : ∀ i0 ∈ U, avg (fun z => negMulLog (avg fun y => c (fun i => if i ∈ U then y i else z i) U) - negMulLog (c z U)) ≤ avg (c · U) * log 2 + ∑ j ∈ U.erase i0, avg (fun z => dPair (c z U) (c (fl (fl z i0) j) U)) := fun i0 hi0 => by
      let U' := U.erase i0; have hU'c : U.card = U'.card + 1 := (Finset.card_erase_add_one hi0).symm; let lift : Finset (Fin n) → Finset (Fin n) := fun T' => if Even T'.card then T' else insert i0 T'; have hodd0 : ∀ W ∈ Uᶜ.powerset, ∀ T ∈ U.powerset, ¬ Even T.card → h (fsetToBool (W ∪ T)) U = 0 := fun W hW T hT hodd => by
        have hhh := hU_hyperplane a U (fsetToBool (W ∪ T)); have hinter : U ∩ (W ∪ T) = T := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]; constructor
          · rintro ⟨hxU, hxW | hxT⟩
            · exact ((Finset.mem_compl.mp (Finset.mem_powerset.mp hW hxW)) hxU).elim
            · exact hxT
          · intro hxT; exact ⟨Finset.mem_powerset.mp hT hxT, Or.inr hxT⟩
        rw [chi_fsetToBool_eq, hinter, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)] at hhh; dsimp [h]; linarith
      have heven_bij : ∀ (G : Finset (Fin n) → ℝ), (∀ T ∈ U.powerset, ¬ Even T.card → G T = 0) → ∑ T ∈ U.powerset, G T = ∑ T' ∈ U'.powerset, G (lift T') := fun G hG0 => by
        rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun T => Even T.card), Finset.sum_eq_zero fun T hT => hG0 T (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2, add_zero]; symm; refine Finset.sum_bij (fun T' _ => lift T') ?_ ?_ ?_ (fun _ _ => rfl)
        · intro T' hT'; have hsub : T' ⊆ U' := Finset.mem_powerset.mp hT'; have hi0T' : i0 ∉ T' := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
          rw [Finset.mem_filter, Finset.mem_powerset]; dsimp [lift]; split_ifs with hev
          · exact ⟨hsub.trans (Finset.erase_subset i0 U), hev⟩
          · exact ⟨Finset.insert_subset_iff.mpr ⟨hi0, hsub.trans (Finset.erase_subset i0 U)⟩, by rw [Finset.card_insert_of_notMem hi0T']; exact (Nat.not_even_iff_odd.mp hev).add_one⟩
        · intro T1 h1 T2 h2 heq; have hi1 : i0 ∉ T1 := fun hm => (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 hm)).1 rfl; have hi2 : i0 ∉ T2 := fun hm => (Finset.mem_erase.mp (Finset.mem_powerset.mp h2 hm)).1 rfl; have her : ∀ T, i0 ∉ T → (lift T).erase i0 = T := fun T hi => (by dsimp [lift]; split_ifs; exact Finset.erase_eq_of_notMem hi; exact Finset.erase_insert hi); have := congrArg (fun S => S.erase i0) heq; rwa [her T1 hi1, her T2 hi2] at this
        · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTU, hev⟩
          refine ⟨T.erase i0, Finset.mem_powerset.mpr (Finset.erase_subset_erase i0 (Finset.mem_powerset.mp hTU)), ?_⟩
          dsimp [lift]; by_cases hi : i0 ∈ T
          · have hodd : ¬ Even (T.erase i0).card := (by have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i0, hi⟩; rw [Finset.card_erase_of_mem hi]; rcases hev with ⟨k, hk⟩; intro ⟨m, hm⟩; omega); rw [if_neg hodd, Finset.insert_erase hi]
          · rw [Finset.erase_eq_of_notMem hi, if_pos hev]
      unfold avg; rw [← Equiv.sum_comp fsetToBool, part_bij_U U]; have hW_step : ∀ W ∈ Uᶜ.powerset, ∑ T ∈ U.powerset, (negMulLog (avg fun y => c (fun i => if i ∈ U then y i else fsetToBool (W ∪ T) i) U) - negMulLog (c (fsetToBool (W ∪ T)) U)) ≤ (∑ T ∈ U.powerset, c (fsetToBool (W ∪ T)) U) * log 2 + ∑ j ∈ U', ∑ T ∈ U.powerset, dPair (c (fsetToBool (W ∪ T)) U) (c (fl (fl (fsetToBool (W ∪ T)) i0) j) U) := fun W hW => by
        let F (T' : Finset (Fin n)) := c (fsetToBool (W ∪ lift T')) U; let μ (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ U'.card * ∑ T' ∈ U'.powerset, G T'; have hsum_cW : ∑ T ∈ U.powerset, c (fsetToBool (W ∪ T)) U = (2 : ℝ) ^ U'.card * μ F := by
          rw [heven_bij _ fun T hT hodd => by dsimp [c]; rw [hodd0 W hW T hT hodd]; ring]; dsimp [μ, F]; rw [inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ U'.card).ne']
        have hsum_LW : ∑ T ∈ U.powerset, negMulLog (c (fsetToBool (W ∪ T)) U) = (2 : ℝ) ^ U'.card * μ (fun T' => negMulLog (F T')) := by
          rw [heven_bij _ fun T hT hodd => by dsimp [c]; rw [hodd0 W hW T hT hodd, zero_pow (by norm_num : 2 ≠ 0), negMulLog_zero]]; dsimp [μ, F]; rw [inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ U'.card).ne']
        have hGW : ∀ T ∈ U.powerset, avg (fun y => c (fun i => if i ∈ U then y i else fsetToBool (W ∪ T) i) U) = (1 / 2) * μ F := fun T hT => (by rw [hsub_eval W hW T hT, hsum_cW, hU'c, pow_succ, inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ U'.card).ne']); have hμ_nn : 0 ≤ μ F := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hLHS_eq : ∑ T ∈ U.powerset, (negMulLog (avg fun y => c (fun i => if i ∈ U then y i else fsetToBool (W ∪ T) i) U) - negMulLog (c (fsetToBool (W ∪ T)) U)) = (∑ T ∈ U.powerset, c (fsetToBool (W ∪ T)) U) * log 2 + (2 : ℝ) ^ U'.card * (negMulLog (μ F) - μ (fun T' => negMulLog (F T'))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun T hT => by rw [hGW T hT], Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, hsum_LW, hsum_cW, hU'c, pow_succ, negMulLog_mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hμ_nn, one_div, log_inv]; ring
        rw [hLHS_eq]; refine add_le_add le_rfl ?_; have hten := mul_le_mul_of_nonneg_left (ent_tensorize_powerset U' F fun _ _ => sq_nonneg _) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ U'.card); refine hten.trans_eq ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
        have hcancel : (2 : ℝ) ^ U'.card * μ (fun T' => dPair (F T') (F (T' ∆ {j}))) = ∑ T' ∈ U'.powerset, dPair (F T') (F (T' ∆ {j})) := (by dsimp [μ]; rw [inv_pow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ U'.card).ne']); rw [hcancel]; symm; have hodd_d : ∀ T ∈ U.powerset, ¬ Even T.card → dPair (c (fsetToBool (W ∪ T)) U) (c (fl (fl (fsetToBool (W ∪ T)) i0) j) U) = 0 := fun T hT hodd => by
          have h1 : h (fsetToBool (W ∪ T)) U = 0 := hodd0 W hW T hT hodd; have h2 : h (fl (fl (fsetToBool (W ∪ T)) i0) j) U = 0 := by
            have hhh := hU_hyperplane a U (fl (fl (fsetToBool (W ∪ T)) i0) j); rw [chi_flip, if_pos (Finset.mem_erase.mp hj).2, chi_flip, if_pos hi0, neg_neg] at hhh; have hinter : U ∩ (W ∪ T) = T := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]; constructor
              · rintro ⟨hxU, hxW | hxT⟩
                · exact ((Finset.mem_compl.mp (Finset.mem_powerset.mp hW hxW)) hxU).elim
                · exact hxT
              · intro hxT; exact ⟨Finset.mem_powerset.mp hT hxT, Or.inr hxT⟩
            rw [chi_fsetToBool_eq, hinter, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)] at hhh; dsimp [h]; linarith
          dsimp [c, dPair]; rw [h1, h2]; simp
        rw [heven_bij _ hodd_d]; refine Finset.sum_congr rfl fun T' hT' => ?_; have hsubT' : T' ⊆ U' := Finset.mem_powerset.mp hT'; have hi0T' : i0 ∉ T' := fun hm => (Finset.mem_erase.mp (hsubT' hm)).1 rfl; have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj).1; have hlift_fl : fsetToBool (W ∪ lift (T' ∆ {j})) = fl (fl (fsetToBool (W ∪ lift T')) i0) j := by
          have hpar : Even (T' ∆ {j}).card ↔ ¬ Even T'.card := by
            by_cases hjT' : j ∈ T'
            · have hsd : T' ∆ {j} = T'.erase j := by ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT']
              rw [hsd, Finset.card_erase_of_mem hjT']; have hpos : 1 ≤ T'.card := Finset.card_pos.mpr ⟨j, hjT'⟩; exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by omega, fun h => by rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩; exact ⟨k, by omega⟩⟩
            · have hsd : T' ∆ {j} = insert j T' := by ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT']
              rw [hsd, Finset.card_insert_of_notMem hjT']; exact ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by omega, fun h => by rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩⟩
          have hi0W : i0 ∉ W := fun hm => (Finset.mem_compl.mp (Finset.mem_powerset.mp hW hm)) hi0; have hjW : j ∉ W := fun hm => (Finset.mem_compl.mp (Finset.mem_powerset.mp hW hm)) (Finset.mem_erase.mp hj).2; ext x; simp only [fsetToBool, fl]; by_cases hxj : x = j
          · rw [hxj, Function.update_self, Function.update_of_ne hj_ne]; dsimp [lift]
            by_cases hev : Even T'.card
            · rw [if_pos hev, if_neg (mt hpar.mp (not_not.mpr hev))]; by_cases hjT' : j ∈ T' <;> simp [Finset.mem_symmDiff, hjW, hj_ne, hjT']
            · rw [if_neg hev, if_pos (hpar.mpr hev)]; by_cases hjT' : j ∈ T' <;> simp [Finset.mem_symmDiff, hjW, hj_ne, hjT']
          · rw [Function.update_of_ne hxj]; by_cases hxi0 : x = i0
            · rw [hxi0, Function.update_self]; dsimp [lift]
              by_cases hev : Even T'.card
              · rw [if_pos hev, if_neg (mt hpar.mp (not_not.mpr hev))]; simp [Finset.mem_symmDiff, hi0W, hi0T', hj_ne.symm]
              · rw [if_neg hev, if_pos (hpar.mpr hev)]; simp [Finset.mem_symmDiff, hi0W, hi0T', hj_ne.symm]
            · rw [Function.update_of_ne hxi0]; dsimp [lift]
              by_cases hev : Even T'.card
              · rw [if_pos hev, if_neg (mt hpar.mp (not_not.mpr hev))]; simp [Finset.mem_symmDiff, hxj, hxi0]
              · rw [if_neg hev, if_pos (hpar.mpr hev)]; simp [Finset.mem_symmDiff, hxj, hxi0]
        dsimp [F]; rw [hlift_fl]
      have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hW_step) h2n_pos.le; rw [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul, ← mul_assoc, ← part_bij_U U (fun Z => c (fsetToBool Z) U), Equiv.sum_comp fsetToBool (c · U)] at hsum_le; refine hsum_le.trans_eq ?_; congr 1
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← part_bij_U U (fun Z => dPair (c (fsetToBool Z) U) (c (fl (fl (fsetToBool Z) i0) j) U))]; exact congrArg ((2 : ℝ)⁻¹ ^ n * ·) (Equiv.sum_comp fsetToBool (fun z => dPair (c z U) (c (fl (fl z i0) j) U)))
    by_cases h2 : 2 ≤ U.card
    · rw [if_pos h2]; have havg_i0 := Finset.sum_le_sum fun i0 hi0 => hpivot i0 hi0; rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at havg_i0; have hUc_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUpos; have hm := mul_le_mul_of_nonneg_left havg_i0 (inv_nonneg.mpr hUc_pos.le); rw [← mul_assoc, inv_mul_cancel₀ hUc_pos.ne', one_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hUc_pos.ne', one_mul] at hm; exact hm
    · rw [if_neg h2, add_zero]; obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hUpos; have her0 : U.erase i0 = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi0]; omega); have h1 := hpivot i0 hi0; rw [her0, Finset.sum_empty, add_zero] at h1; exact h1
private lemma op1_4a_sum_wt_qt {n : ℕ} (a : (Fin n → Bool) → ℝ) : let p S := fh a S ^ 2; let h z U := fh (fun x => a x * a (x ∆ z)) U; let c z U := h z U ^ 2
    let w U V := p U * p V / ((U ∆ V).card : ℝ); let D := ∑ U, ∑ V, 2 * ((U \ V).card : ℝ) * ((V \ U).card : ℝ) * w U V
    let idx : Finset (Σ _ : Finset (Fin n), Σ _ : Fin n, Σ _ : Fin n, Fin n → Bool) := (Finset.univ.filter fun U : Finset (Fin n) => 2 ≤ U.card).sigma fun U => U.sigma fun i0 => (U.erase i0).sigma fun _ => Finset.univ
    let wt : (Σ _ : Finset (Fin n), Σ _ : Fin n, Σ _ : Fin n, Fin n → Bool) → ℝ := fun t => (t.1.card : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((c t.2.2.2 t.1 + c (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1) / 2)
    let qt : (Σ _ : Finset (Fin n), Σ _ : Fin n, Σ _ : Fin n, Fin n → Bool) → ℝ := fun t => (h t.2.2.2 t.1 - h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1) ^ 2 / (2 * (c t.2.2.2 t.1 + c (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1))
    ∑ t ∈ idx, wt t * qt t = D := by
  intro p h c w D idx wt qt; have hpt : ∀ t ∈ idx, wt t * qt t = (t.1.card : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((h t.2.2.2 t.1 - h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1) / 2) ^ 2 := fun t _ => by
    dsimp [wt, qt, c]; rcases (add_nonneg (sq_nonneg (h t.2.2.2 t.1)) (sq_nonneg (h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1))).eq_or_lt with h0 | hp
    · have h1 : h t.2.2.2 t.1 = 0 := (by nlinarith [sq_nonneg (h t.2.2.2 t.1), sq_nonneg (h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1)]); have h2 : h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1 = 0 := (by nlinarith [sq_nonneg (h t.2.2.2 t.1), sq_nonneg (h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1)]); rw [h1, h2]; ring
    · field_simp [hp.ne']
  rw [Finset.sum_congr rfl hpt]; dsimp [idx]; simp_rw [Finset.sum_sigma]; have hparse_pair : ∀ U (i0 j : Fin n), ∑ z : Fin n → Bool, (U.card : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((h z U - h (fl (fl z i0) j) U) / 2) ^ 2 = (U.card : ℝ)⁻¹ * ∑ R : Finset (Fin n) with (i0 ∈ R) ≠ (j ∈ R), p R * p (R ∆ U) := fun U i0 j => by
    rw [show ∑ z : Fin n → Bool, (U.card : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((h z U - h (fl (fl z i0) j) U) / 2) ^ 2 = (U.card : ℝ)⁻¹ * avg (fun z => ((h z U - h (fl (fl z i0) j) U) / 2) ^ 2) by unfold avg; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]; congr 1; rw [← parseval]; let δ : (Fin n → Bool) → ℝ := fun z => (h z U - h (fl (fl z i0) j) U) / 2
    have hfh_δ : ∀ R : Finset (Fin n), fh δ R ^ 2 = if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0 := fun R => by
      have h1 : fh δ R = (fh (h · U) R - fh (fun z => h (fl (fl z i0) j) U) R) / 2 := by
        dsimp [δ, fh]; rw [show (fun x => (h x U - h (fl (fl x i0) j) U) / 2 * chi R x) = fun x => (1 / 2) * (h x U * chi R x - h (fl (fl x i0) j) U * chi R x) from funext fun _ => by ring, avg_const_mul, avg_sub]; ring
      have h2 : fh (fun z => h (fl (fl z i0) j) U) R = (if i0 ∈ R then -1 else 1) * (if j ∈ R then -1 else 1) * fh (h · U) R := by rw [fh_fl (fun z => h (fl z j) U) i0 R, fh_fl (h · U) j R]; split_ifs <;> ring
      rw [h1, h2, fh_hU_coeff]; dsimp [p]; by_cases hi : i0 ∈ R <;> by_cases hj : j ∈ R <;> simp [hi, hj] <;> ring
    rw [Finset.sum_congr rfl fun R _ => hfh_δ R, ← Finset.sum_filter]
  have hU_eval : ∀ U : Finset (Fin n), 2 ≤ U.card → ∑ i0 ∈ U, ∑ j ∈ U.erase i0, ∑ z : Fin n → Bool, (U.card : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((h z U - h (fl (fl z i0) j) U) / 2) ^ 2 = ∑ R : Finset (Fin n), 2 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) * (p R * p (R ∆ U) / (U.card : ℝ)) := fun U _ => by
    simp_rw [hparse_pair, ← Finset.mul_sum, Finset.sum_filter]; have hsw : ∑ i0 ∈ U, ∑ R : Finset (Fin n), ∑ j ∈ U.erase i0, (if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0) = ∑ R : Finset (Fin n), ∑ i0 ∈ U, ∑ j ∈ U.erase i0, (if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0) := Finset.sum_comm
    rw [show (∑ i0 ∈ U, ∑ j ∈ U.erase i0, ∑ R : Finset (Fin n), (if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0)) = ∑ R : Finset (Fin n), ∑ i0 ∈ U, ∑ j ∈ U.erase i0, (if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0) by
      rw [← hsw]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    have hcnt : ∑ i0 ∈ U, ∑ j ∈ U.erase i0, (if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0) = 2 * ((R ∩ U).card : ℝ) * ((U \ R).card : ℝ) * (p R * p (R ∆ U)) := by
      have hinner : ∀ i0 ∈ U, ∑ j ∈ U.erase i0, (if (i0 ∈ R) ≠ (j ∈ R) then p R * p (R ∆ U) else 0) = (if i0 ∈ R then ((U \ R).card : ℝ) else ((R ∩ U).card : ℝ)) * (p R * p (R ∆ U)) := fun i0 hi0 => by
        by_cases hiR : i0 ∈ R
        · rw [if_pos hiR, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 3
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, hiR]; constructor
          · rintro ⟨⟨_, hjU⟩, hj⟩; exact ⟨hjU, by tauto⟩
          · rintro ⟨hjU, hjR⟩; exact ⟨⟨fun e => hjR (e ▸ hiR), hjU⟩, by tauto⟩
        · rw [if_neg hiR, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 3
          ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, hiR]; constructor
          · rintro ⟨⟨_, hjU⟩, hj⟩; exact ⟨by tauto, hjU⟩
          · rintro ⟨hjR, hjU⟩; exact ⟨⟨fun e => hiR (e ▸ hjR), hjU⟩, by tauto⟩
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not U (fun i0 => i0 ∈ R)]; have hA : ∑ i0 ∈ U.filter (fun i0 => i0 ∈ R), (if i0 ∈ R then ((U \ R).card : ℝ) else ((R ∩ U).card : ℝ)) = ((R ∩ U).card : ℝ) * ((U \ R).card : ℝ) := by rw [Finset.sum_congr rfl fun i0 h => if_pos (Finset.mem_filter.mp h).2, Finset.sum_const, nsmul_eq_mul]; congr 3; ext x; simp [and_comm]
      have hB : ∑ i0 ∈ U.filter (fun i0 => i0 ∉ R), (if i0 ∈ R then ((U \ R).card : ℝ) else ((R ∩ U).card : ℝ)) = ((U \ R).card : ℝ) * ((R ∩ U).card : ℝ) := (by rw [Finset.sum_congr rfl fun i0 h => if_neg (Finset.mem_filter.mp h).2, Finset.sum_const, nsmul_eq_mul]; congr 3; ext x; simp [Finset.mem_sdiff]); rw [hA, hB]; ring
    have hs1 : R \ (R ∆ U) = R ∩ U := by ext x; by_cases hR : x ∈ R <;> by_cases hU : x ∈ U <;> simp [hR, hU]
    have hs2 : (R ∆ U) \ R = U \ R := by ext x; by_cases hR : x ∈ R <;> by_cases hU : x ∈ U <;> simp [hR, hU]
    rw [hcnt, hs1, hs2]; ring
  rw [Finset.sum_congr rfl fun U hU => hU_eval U (Finset.mem_filter.mp hU).2]; have hall : ∑ U : Finset (Fin n) with 2 ≤ U.card, ∑ R : Finset (Fin n), 2 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) * (p R * p (R ∆ U) / (U.card : ℝ)) = ∑ U : Finset (Fin n), ∑ R : Finset (Fin n), 2 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) * (p R * p (R ∆ U) / (U.card : ℝ)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => ?_; split_ifs with h2
    · rfl
    · symm; refine Finset.sum_eq_zero fun R _ => ?_
      have h1 : (R \ (R ∆ U)).card = 0 ∨ ((R ∆ U) \ R).card = 0 := by
        have hs1 : (R \ (R ∆ U)).card + ((R ∆ U) \ R).card = U.card := by
          have hdis : Disjoint (R \ (R ∆ U)) ((R ∆ U) \ R) := disjoint_sdiff_sdiff; have hun : (R \ (R ∆ U)) ∪ ((R ∆ U) \ R) = U := by ext x; by_cases hR : x ∈ R <;> by_cases hU : x ∈ U <;> simp [hR, hU]
          rw [← Finset.card_union_of_disjoint hdis, hun]
        omega
      rcases h1 with h0 | h0 <;> (rw [h0]; simp)
  rw [hall, Finset.sum_comm]; dsimp [D, w]; refine Finset.sum_congr rfl fun R _ => ?_; exact Finset.sum_bij (fun U _ => R ∆ U) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ e => by have := congrArg (R ∆ ·) e; simpa using this)
    (fun V _ => ⟨R ∆ V, Finset.mem_univ _, by simp⟩) (fun U _ => by simp only [symmDiff_symmDiff_cancel_left])
private theorem thm2_op1_4a {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha : avg (fun x => a x ^ 2) = 1) : let p S := fh a S ^ 2; let h z U := fh (fun x => a x * a (x ∆ z)) U; let c z U := h z U ^ 2
    let T := 2 * ((∑ i, infC a i) - ∑ j, infC a j ^ 2); let u := 1 - ∑ S, p S ^ 2; let w U V := p U * p V / ((U ∆ V).card : ℝ); let M := ∑ U with 2 ≤ U.card, avg (c · U) * ((U.card : ℝ) - 1); let D := ∑ U, ∑ V, 2 * ((U \ V).card : ℝ) * ((V \ U).card : ℝ) * w U V; let E := ∑ U, ∑ V, (((U.card : ℝ) - (V.card : ℝ)) ^ 2) * w U V; M = T - u ∧ 2 * D = T - E ∧ (∀ m : ℕ, 2 * ((∑ i, infC a i) - 3 * (m : ℝ)) * (∑ U with m ≥ U.card, p U) ≤ E) ∧
    ∑ U, avg (fun z => negMulLog (avg fun y => c (fun i => if i ∈ U then y i else z i) U) - negMulLog (c z U)) ≤ u * log 2 + M * gphi (D / M) := by
  intro p h c T u w M D E; have hparse1 : ∑ S : Finset (Fin n), p S = 1 := (by dsimp [p]; rw [parseval, ha]); have hsum_c : ∑ U : Finset (Fin n), avg (c · U) = 1 := by
    dsimp [c, h]; simp_rw [avg_c_eq_conv]; rw [Finset.sum_comm]
    have hT : ∀ S : Finset (Fin n), ∑ U : Finset (Fin n), p S * p (S ∆ U) = p S := fun S => by
      rw [← Finset.mul_sum]; have : ∑ U : Finset (Fin n), p (S ∆ U) = ∑ V : Finset (Fin n), p V := Finset.sum_bij (fun U _ => S ∆ U) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ e => by have := congrArg (S ∆ ·) e; simpa using this)
          (fun V _ => ⟨S ∆ V, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [this, hparse1, mul_one]
    exact (Finset.sum_congr rfl fun S _ => hT S).trans hparse1
  have hc0 : avg (c · ∅) = ∑ S : Finset (Fin n), p S ^ 2 := by
    dsimp [c, h, p]; rw [avg_c_eq_conv]; exact Finset.sum_congr rfl fun S _ => by rw [show S ∆ ∅ = S by simp]; ring
  have hsum_card : ∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) = T := by
    have hcard_j : ∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) = ∑ j : Fin n, ∑ U with j ∈ U, avg (c · U) := by simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun U _ => ?_; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; exact_mod_cast congrArg Finset.card (by ext j; simp : U = Finset.univ.filter (fun j : Fin n => j ∈ U))
    rw [hcard_j]; have hcoord : ∀ j : Fin n, ∑ U with j ∈ U, avg (c · U) = 2 * infC a j * (1 - infC a j) := fun j => by
      have hcomp : ∑ S with j ∉ S, p S = 1 - infC a j := (by have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => j ∈ S) p; dsimp [p, infC] at hsp ⊢; linarith); dsimp only [c, h]; simp_rw [avg_c_eq_conv]; rw [Finset.sum_comm]
      have hS : ∀ S : Finset (Fin n), ∑ U with j ∈ U, p S * p (S ∆ U) = if j ∈ S then p S * (1 - infC a j) else p S * infC a j := fun S => by
        rw [← Finset.mul_sum]; by_cases hjS : j ∈ S
        · rw [if_pos hjS]; congr 1; rw [← hcomp]
          exact Finset.sum_bij (fun U _ => S ∆ U) (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjS, (Finset.mem_filter.mp hU).2]⟩)
            (fun _ _ _ _ e => by have := congrArg (S ∆ ·) e; simpa using this) (fun V hV => ⟨S ∆ V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjS, (Finset.mem_filter.mp hV).2]⟩, by
        simp⟩) (fun _ _ => rfl)
        · rw [if_neg hjS]; congr 1; unfold infC
          exact Finset.sum_bij (fun U _ => S ∆ U) (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjS, (Finset.mem_filter.mp hU).2]⟩)
            (fun _ _ _ _ e => by have := congrArg (S ∆ ·) e; simpa using this) (fun V hV => ⟨S ∆ V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjS, (Finset.mem_filter.mp hV).2]⟩, by simp⟩) (fun _ _ => rfl)
      rw [Finset.sum_congr rfl fun S _ => hS S, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => j ∈ S)]; have h1 : ∑ S with j ∈ S, (if j ∈ S then p S * (1 - infC a j) else p S * infC a j) = infC a j * (1 - infC a j) := by rw [Finset.sum_congr rfl fun S hS => if_pos (Finset.mem_filter.mp hS).2, ← Finset.sum_mul]; rfl
      have h2 : ∑ S with j ∉ S, (if j ∈ S then p S * (1 - infC a j) else p S * infC a j) = (1 - infC a j) * infC a j := (by rw [Finset.sum_congr rfl fun S hS => if_neg (Finset.mem_filter.mp hS).2, ← Finset.sum_mul, hcomp]); rw [h1, h2]; ring
    simp_rw [hcoord, show ∀ j : Fin n, 2 * infC a j * (1 - infC a j) = 2 * infC a j - 2 * infC a j ^ 2 from fun _ => by ring]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; dsimp [T]; ring
  have hM_eq : M = T - u := by
    have hsplit : ∑ U : Finset (Fin n), (if U = ∅ then 0 else avg (c · U) * ((U.card : ℝ) - 1)) = M := by
      dsimp [M]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => ?_; by_cases hU0 : U = ∅; · subst hU0; simp
      · have hpos : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
        by_cases h2 : 2 ≤ U.card; · rw [if_neg hU0, if_pos h2]
        · have h1 : U.card = 1 := (by omega); rw [if_neg hU0, if_neg h2, h1]; norm_num
    rw [← hsplit]; have hadd : ∑ U : Finset (Fin n), (if U = ∅ then 0 else avg (c · U) * ((U.card : ℝ) - 1)) = (∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U)) - (∑ U : Finset (Fin n), avg (c · U) - avg (c · ∅)) := by
      have h1 : ∑ U : Finset (Fin n), (if U = ∅ then (0 : ℝ) else avg (c · U) * ((U.card : ℝ) - 1)) = ∑ U : Finset (Fin n), ((U.card : ℝ) * avg (c · U) - avg (c · U)) + avg (c · ∅) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), ← Finset.add_sum_erase Finset.univ (fun U => (U.card : ℝ) * avg (c · U) - avg (c · U)) (Finset.mem_univ ∅)]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_sub, ite_true, zero_add]; have her : ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), (if U = ∅ then (0 : ℝ) else avg (c · U) * ((U.card : ℝ) - 1)) = ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), ((U.card : ℝ) * avg (c · U) - avg (c · U)) :=
          Finset.sum_congr rfl fun U hU => by rw [if_neg (Finset.mem_erase.mp hU).1]; ring
        rw [her]; ring
      rw [h1, Finset.sum_sub_distrib]; ring
    rw [hadd, hsum_card, hsum_c, hc0]
  have h2D_eq : 2 * D = T - E := by
    have hT_uv : T = ∑ U : Finset (Fin n), ∑ V : Finset (Fin n), ((U ∆ V).card : ℝ) * p U * p V := by
      rw [← hsum_card]; dsimp only [c, h]; simp_rw [avg_c_eq_conv, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun U _ => ?_
      exact Finset.sum_bij (fun S _ => U ∆ S) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ e => by have := congrArg (U ∆ ·) e; simpa using this)
        (fun V _ => ⟨U ∆ V, Finset.mem_univ _, by simp⟩) (fun S _ => by simp only [symmDiff_symmDiff_cancel_left]; ring)
    have hsum_DE : 2 * D + E = T := by
      rw [hT_uv]; dsimp [D, E, w]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun U _ => ?_; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun V _ => ?_; by_cases hUV : U = V
      · subst hUV; simp
      · have hsd_pos : (0 : ℝ) < ((U ∆ V).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.symmDiff_nonempty.mpr hUV))
        have hsd_eq : ((U ∆ V).card : ℝ) = ((U \ V).card : ℝ) + ((V \ U).card : ℝ) := (by rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]); have hdiff_eq : (U.card : ℝ) - (V.card : ℝ) = ((U \ V).card : ℝ) - ((V \ U).card : ℝ) := by
          have h1 : (U.card : ℝ) = ((U \ V).card : ℝ) + ((U ∩ V).card : ℝ) := (by exact_mod_cast (Finset.card_sdiff_add_card_inter U V).symm); have h2 : (V.card : ℝ) = ((V \ U).card : ℝ) + ((V ∩ U).card : ℝ) := (by exact_mod_cast (Finset.card_sdiff_add_card_inter V U).symm); rw [Finset.inter_comm] at h2; linarith
        have halg : 4 * ((U \ V).card : ℝ) * ((V \ U).card : ℝ) + ((U.card : ℝ) - (V.card : ℝ)) ^ 2 = ((U ∆ V).card : ℝ) ^ 2 := (by rw [hsd_eq, hdiff_eq]; ring); have hrew : 2 * (2 * ((U \ V).card : ℝ) * ((V \ U).card : ℝ) * (p U * p V / ((U ∆ V).card : ℝ))) + ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * (p U * p V / ((U ∆ V).card : ℝ)) = (4 * ((U \ V).card : ℝ) * ((V \ U).card : ℝ) + ((U.card : ℝ) - (V.card : ℝ)) ^ 2) / ((U ∆ V).card : ℝ) * (p U * p V) := by ring
        rw [hrew, halg, sq, mul_div_cancel_right₀ _ hsd_pos.ne']; ring
    linarith
  have hfloor : ∀ m : ℕ, 2 * ((∑ i, infC a i) - 3 * (m : ℝ)) * (∑ U with m ≥ U.card, p U) ≤ E := fun m => by
    have hpt_nn : ∀ U V : Finset (Fin n), 0 ≤ ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * w U V := fun U V => mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)); have hsplit_E : (∑ U with m ≥ U.card, ∑ V with ¬ m ≥ V.card, ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * w U V) + (∑ U with ¬ m ≥ U.card, ∑ V with m ≥ V.card, ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * w U V) ≤ E := by
      dsimp [E]; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => m ≥ U.card)]; refine add_le_add (Finset.sum_le_sum fun U _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun V _ _ => hpt_nn U V)
        (Finset.sum_le_sum fun U _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun V _ _ => hpt_nn U V)
    have hsymm_E : ∑ U with ¬ m ≥ U.card, ∑ V with m ≥ V.card, ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * w U V = ∑ U with m ≥ U.card, ∑ V with ¬ m ≥ V.card, ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * w U V := by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun U _ => ?_; dsimp [w]; rw [symmDiff_comm]; ring
    have hterm_lb : ∀ U ∈ Finset.univ.filter (fun S : Finset (Fin n) => m ≥ S.card), ∀ V ∈ Finset.univ.filter (fun S : Finset (Fin n) => ¬ m ≥ S.card), ((V.card : ℝ) - 3 * (m : ℝ)) * (p U * p V) ≤ ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * w U V := fun U hU V hV => by
      have hUm : U.card ≤ m := (Finset.mem_filter.mp hU).2; have hVm : m < V.card := Nat.lt_of_not_ge (Finset.mem_filter.mp hV).2; have hUV_ne : U ≠ V := fun e => (by subst e; omega); have hsd_pos : (0 : ℝ) < ((U ∆ V).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.symmDiff_nonempty.mpr hUV_ne)); have hsd_le : ((U ∆ V).card : ℝ) ≤ (V.card : ℝ) + (m : ℝ) := by
        have h1 : (U ∆ V).card ≤ U.card + V.card := (by rw [Finset.symmDiff_def]; exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card Finset.sdiff_subset))); have h2 : (U.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hUm; exact_mod_cast (h1.trans (Nat.add_le_add_right hUm V.card) |>.trans_eq (Nat.add_comm _ _))
      have hrat : (V.card : ℝ) - 3 * (m : ℝ) ≤ ((U.card : ℝ) - (V.card : ℝ)) ^ 2 / ((U ∆ V).card : ℝ) := by
        rw [le_div_iff₀ hsd_pos]; have hUm_r : (U.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hUm; have hVm_r : (m : ℝ) < (V.card : ℝ) := Nat.cast_lt.mpr hVm; have h1 : ((V.card : ℝ) - (m : ℝ)) ^ 2 ≤ ((U.card : ℝ) - (V.card : ℝ)) ^ 2 := (by nlinarith); have h2 : ((V.card : ℝ) - 3 * (m : ℝ)) * ((V.card : ℝ) + (m : ℝ)) ≤ ((V.card : ℝ) - (m : ℝ)) ^ 2 := by nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
        rcases le_or_gt ((V.card : ℝ) - 3 * (m : ℝ)) 0 with hnp | hpos
        · exact (mul_nonpos_of_nonpos_of_nonneg hnp hsd_pos.le).trans (sq_nonneg _)
        · exact (mul_le_mul_of_nonneg_left hsd_le hpos.le).trans (h2.trans h1)
      have hm := mul_le_mul_of_nonneg_right hrat (mul_nonneg (sq_nonneg (fh a U)) (sq_nonneg (fh a V))); dsimp [w]; linarith [show ((U.card : ℝ) - (V.card : ℝ)) ^ 2 / ((U ∆ V).card : ℝ) * (p U * p V) = ((U.card : ℝ) - (V.card : ℝ)) ^ 2 * (p U * p V / ((U ∆ V).card : ℝ)) by ring]
    have hV_sum : (∑ i, infC a i) - 3 * (m : ℝ) ≤ ∑ V with ¬ m ≥ V.card, ((V.card : ℝ) - 3 * (m : ℝ)) * p V := by
      rw [sum_infC_eq_card]; have h1 : ∑ S : Finset (Fin n), ((S.card : ℝ) - 3 * (m : ℝ)) * p S = (∑ S : Finset (Fin n), (S.card : ℝ) * p S) - 3 * (m : ℝ) := (by simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hparse1, mul_one]); rw [← h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => m ≥ S.card)]; have hlow : ∑ S with m ≥ S.card, ((S.card : ℝ) - 3 * (m : ℝ)) * p S ≤ 0 := Finset.sum_nonpos fun S hS =>
        mul_nonpos_of_nonpos_of_nonneg (by have : (S.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hS).2; linarith) (sq_nonneg _)
      linarith
    have hdouble := Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun V hV => hterm_lb U hU V hV; have hfac : ∑ U with m ≥ U.card, ∑ V with ¬ m ≥ V.card, ((V.card : ℝ) - 3 * (m : ℝ)) * (p U * p V) = (∑ V with ¬ m ≥ V.card, ((V.card : ℝ) - 3 * (m : ℝ)) * p V) * (∑ U with m ≥ U.card, p U) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun U _ => ?_; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun V _ => by ring
    rw [hfac] at hdouble; have hW_nn : 0 ≤ ∑ U with m ≥ U.card, p U := Finset.sum_nonneg fun _ _ => sq_nonneg _; have h2m := mul_le_mul_of_nonneg_right hV_sum hW_nn; linarith
  refine ⟨hM_eq, h2D_eq, hfloor, ?_⟩
  have hsum_U := Finset.sum_le_sum fun U (_ : U ∈ Finset.univ) => op1_4a_U_sub a U; rw [Finset.sum_add_distrib] at hsum_U; have hu_sum : ∑ U : Finset (Fin n), (if U = ∅ then (0 : ℝ) else avg (c · U) * log 2) = u * log 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), if_pos rfl, zero_add]; have h1 : ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), (if U = ∅ then (0 : ℝ) else avg (c · U) * log 2) = (∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), avg (c · U)) * log 2 := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun U hU => if_neg (Finset.mem_erase.mp hU).1
    have h2 : ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), avg (c · U) = 1 - avg (c · ∅) := (by have := Finset.add_sum_erase Finset.univ (fun U => avg (c · U)) (Finset.mem_univ ∅); linarith); rw [h1, h2, hc0]
  rw [hu_sum] at hsum_U; refine hsum_U.trans (add_le_add le_rfl ?_); rw [← Finset.sum_filter]; let idx : Finset (Σ U : Finset (Fin n), Σ i0 : Fin n, Σ j : Fin n, Fin n → Bool) := (Finset.univ.filter fun U : Finset (Fin n) => 2 ≤ U.card).sigma fun U =>
      U.sigma fun i0 => (U.erase i0).sigma fun j => Finset.univ
  let wt : (Σ U : Finset (Fin n), Σ i0 : Fin n, Σ j : Fin n, Fin n → Bool) → ℝ := fun t => (t.1.card : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((c t.2.2.2 t.1 + c (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1) / 2); let qt : (Σ U : Finset (Fin n), Σ i0 : Fin n, Σ j : Fin n, Fin n → Bool) → ℝ := fun t => (h t.2.2.2 t.1 - h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1) ^ 2 / (2 * (c t.2.2.2 t.1 + c (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1)); have hwt_nn : ∀ t ∈ idx, 0 ≤ wt t := fun t _ => by dsimp [wt, c]; positivity
  have hqt_mem : ∀ t ∈ idx, qt t ∈ Set.Icc (0 : ℝ) 1 := fun t _ => by
    dsimp [qt, c]; refine ⟨by positivity, ?_⟩
    rcases (add_nonneg (sq_nonneg (h t.2.2.2 t.1)) (sq_nonneg (h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1))).eq_or_lt with h0 | hp
    · rw [← h0, mul_zero, div_zero]; exact zero_le_one
    · rw [div_le_one (by linarith)]; nlinarith [sq_nonneg (h t.2.2.2 t.1 + h (fl (fl t.2.2.2 t.2.1) t.2.2.1) t.1)]
  have hsum_dPair : ∑ U with 2 ≤ U.card, (U.card : ℝ)⁻¹ * ∑ i0 ∈ U, ∑ j ∈ U.erase i0, avg (fun z => dPair (c z U) (c (fl (fl z i0) j) U)) = ∑ t ∈ idx, wt t * gphi (qt t) := by
    dsimp [idx]; simp_rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun U _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i0 _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; unfold avg; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_; dsimp [wt, qt, c]; rw [dPair_sq_eq_gphi]; ring
  have hsum_wt : ∑ t ∈ idx, wt t = M := by
    dsimp [idx, M]; simp_rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun U hU => ?_; have hUc : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_filter.mp hU).2; omega); have hinner : ∀ i0 ∈ U, ∀ j ∈ U.erase i0, ∑ z : Fin n → Bool, wt ⟨U, i0, j, z⟩ = (U.card : ℝ)⁻¹ * avg (c · U) := fun i0 _ j hj => by
      have h1 : ∑ z : Fin n → Bool, wt ⟨U, i0, j, z⟩ = (U.card : ℝ)⁻¹ * (avg (c · U) + avg (fun z => c (fl (fl z i0) j) U)) / 2 := (by dsimp [wt, avg]; rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]; ring); have hij : j ≠ i0 := (Finset.mem_erase.mp hj).1; have hfl_comm : ∀ z, fl (fl z i0) j = fl (fl z j) i0 := fun z => by
        ext k; by_cases hk1 : k = i0
        · subst hk1; simp [fl, hij.symm]
        · by_cases hk2 : k = j <;> simp [fl, hk1, hk2, hij]
      rw [h1, show (fun z => c (fl (fl z i0) j) U) = fun z => c (fl (fl z j) i0) U from funext fun z => by rw [hfl_comm], avg_flip j (fun z => c (fl z i0) U), avg_flip i0 (c · U)]; ring
    rw [Finset.sum_congr rfl fun i0 hi0 => Finset.sum_congr rfl fun j hj => hinner i0 hi0 j hj]; have hcard_er : ∀ i0 ∈ U, ((U.erase i0).card : ℝ) = (U.card : ℝ) - 1 := fun i0 hi0 => (by rw [Finset.card_erase_of_mem hi0, Nat.cast_sub (by have := (Finset.mem_filter.mp hU).2; omega)]; simp); simp_rw [Finset.sum_const, nsmul_eq_mul]; rw [Finset.sum_congr rfl fun i0 hi0 => by rw [hcard_er i0 hi0], Finset.sum_const, nsmul_eq_mul]; field_simp [hUc]
  have hsum_wt_qt : ∑ t ∈ idx, wt t * qt t = D := op1_4a_sum_wt_qt a; rw [hsum_dPair]
  rcases (Finset.sum_nonneg hwt_nn).eq_or_lt with hM0 | hMpos
  · have hM_z : M = 0 := (by linarith); have hzero : ∀ t ∈ idx, wt t = 0 := fun t ht => (Finset.sum_eq_zero_iff_of_nonneg hwt_nn).mp hM0.symm t ht; rw [Finset.sum_eq_zero fun t ht => (by rw [hzero t ht, zero_mul]), hM_z, zero_mul]
  · have hj := concave_weighted_sum_le gphi_concaveOn idx wt qt hwt_nn hqt_mem hMpos; rwa [hsum_wt, hsum_wt_qt] at hj
private theorem thm2_op1_4b {n : ℕ} (a : (Fin n → Bool) → ℝ) (hbool : ∀ x, a x ^ 2 = 1) (j : Fin n) : let h z U := fh (fun x => a x * a (x ∆ z)) U; let c z U := h z U ^ 2
    let t := 1 - 2 * infC a j; let E x := a x * a (fl x j); let P z := (1 + avg fun x => E x * E (x ∆ z)) / 2; let f P := P * psi √(1 - (t / P) ^ 2)
    (∑ U with j ∉ U, avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2) - negMulLog (c z U)) ≤ avg (f ∘ P)) ∧
    (avg (f ∘ P) ≤ f ((1 + t ^ 2) / 2)) ∧
    (∀ z, (∑ U with j ∉ U, h z U * h (fl z j) U = t) ∧ (P z = ∑ U with j ∉ U, c z U)) := by
  intro h c t E P f; have hfl_xor : ∀ x z : Fin n → Bool, x ∆ fl z j = fl (x ∆ z) j := fun x z => by ext k; by_cases hk : k = j <;> simp [fl, Pi.symmDiff_apply, hk]
  have hprod_di : ∀ (g : (Fin n → Bool) → ℝ), (∀ x, g x ^ 2 = 1) → ∀ x, g x * g (fl x j) = 1 - 2 * di g j x ^ 2 := fun g hg x => by
    have hdi : di g j x ^ 2 = ((g x - g (fl x j)) / 2) ^ 2 := by
      unfold di fl; cases hxj : x j
      · have hf : update x j false = x := by ext k; by_cases hk : k = j <;> simp [hk, hxj]
        simp [hf]
      · have ht : update x j true = x := by ext k; by_cases hk : k = j <;> simp [hk, hxj]
        simp [ht]; ring
    rw [hdi]; nlinarith [hg x, hg (fl x j)]
  have hlaw : ∀ z : Fin n → Bool, (∑ U with j ∉ U, h z U * h (fl z j) U = t) ∧ (P z = ∑ U with j ∉ U, c z U) := fun z => by
    constructor
    · have hkill : ∀ U : Finset (Fin n), j ∈ U → h z U * h (fl z j) U = 0 := fun U hjU => by
        have h1 := hU_hyperplane a U z; have h2 := hU_hyperplane a U (fl z j); rw [chi_flip, if_pos hjU] at h2; have hcsq : chi U z ^ 2 = 1 := (by unfold chi; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => sgn_sq _); have hprod : h z U * h (fl z j) U = -(chi U z ^ 2) * (h z U * h (fl z j) U) := by dsimp [h]; (conv_lhs => rw [h1, h2]); ring
        nlinarith [hcsq, hprod]
      have hfull : ∑ U with j ∉ U, h z U * h (fl z j) U = ∑ U : Finset (Fin n), h z U * h (fl z j) U := (by rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => j ∈ U), Finset.sum_eq_zero fun U hU => hkill U (Finset.mem_filter.mp hU).2, zero_add]); rw [hfull]; dsimp [h]; rw [parseval_inner]
      have hpt : (fun x => a x * a (x ∆ z) * (a x * a (x ∆ fl z j))) = fun x => a (x ∆ z) * a (fl (x ∆ z) j) := funext fun x => (by rw [hfl_xor]; linear_combination (a (x ∆ z) * a (fl (x ∆ z) j)) * hbool x); rw [hpt, avg_symmDiff z (fun y => a y * a (fl y j)), show (fun y => a y * a (fl y j)) = fun y => 1 - 2 * di a j y ^ 2 from funext (hprod_di a hbool), avg_sub, avg_const, avg_const_mul, avg_di_sq_eq_infC]
    · let gz : (Fin n → Bool) → ℝ := fun x => a x * a (x ∆ z)
      have hgz1 : ∀ x, gz x ^ 2 = 1 := fun x => (by dsimp [gz]; rw [mul_pow, hbool, hbool, mul_one]); have hsum1 : ∑ U : Finset (Fin n), c z U = 1 := (by change ∑ U, fh gz U ^ 2 = 1; rw [parseval, show (fun x => gz x ^ 2) = fun _ => 1 from funext hgz1, avg_const]); have hcomp : ∑ U with j ∉ U, c z U = 1 - infC gz j := by
        have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => j ∈ U) (fun U => c z U); rw [hsum1] at this; change ∑ U with j ∈ U, fh gz U ^ 2 + ∑ U with j ∉ U, c z U = 1 at this; unfold infC; linarith
      rw [hcomp, ← avg_di_sq_eq_infC]; have hfl_xor_l : ∀ x : Fin n → Bool, fl x j ∆ z = fl (x ∆ z) j := fun x => by ext k; by_cases hk : k = j <;> simp [fl, Pi.symmDiff_apply, hk]
      have hE_eq : ∀ x, E x * E (x ∆ z) = 1 - 2 * di gz j x ^ 2 := fun x => (by rw [← hprod_di gz hgz1 x]; dsimp [gz, E]; rw [hfl_xor_l]; ring); dsimp [P]; rw [show (fun x => E x * E (x ∆ z)) = fun x => 1 - 2 * di gz j x ^ 2 from funext hE_eq, avg_sub, avg_const, avg_const_mul]; ring
  have hE_fl : ∀ x, E (fl x j) = E x := fun x => (by dsimp [E]; rw [fl_fl, mul_comm]); have hP_fl : ∀ z, P (fl z j) = P z := fun z => by
    dsimp [P]; congr 2; exact congrArg avg (funext fun x => by rw [hfl_xor, hE_fl])
  have hP_ge_abs : ∀ z, |t| ≤ P z ∧ P z ≤ 1 := fun z => by
    obtain ⟨htz, hPz⟩ := hlaw z; have hPz' := (hlaw (fl z j)).2; rw [hP_fl] at hPz'; have habs : |t| ≤ (∑ U with j ∉ U, (c z U + c (fl z j) U) / 2) := by rw [← htz]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_); dsimp [c]; exact abs_le.mpr ⟨by nlinarith [sq_nonneg (h z U + h (fl z j) U)], by nlinarith [sq_nonneg (h z U - h (fl z j) U)]⟩
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← hPz, ← hPz'] at habs; have hle1 : P z ≤ 1 := by
      dsimp [P]; have hE1 : ∀ x, E x * E (x ∆ z) ≤ 1 := fun x => by have h1 : E x ^ 2 = 1 := (by dsimp [E]; rw [mul_pow, hbool, hbool, mul_one]); have h2 : E (x ∆ z) ^ 2 = 1 := (by dsimp [E]; rw [mul_pow, hbool, hbool, mul_one]); nlinarith [sq_nonneg (E x - E (x ∆ z))]
      linarith [avg_mono hE1, avg_const (n := n) (1 : ℝ)]
    exact ⟨by linarith, hle1⟩
  have hstep1 : ∑ U with j ∉ U, avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2) - negMulLog (c z U)) ≤ avg (f ∘ P) := by
    have hrew : ∑ U with j ∉ U, avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2) - negMulLog (c z U)) = avg (fun z => ∑ U with j ∉ U, dPair (c z U) (c (fl z j) U)) := by
      rw [avg_sum]; refine Finset.sum_congr rfl fun U _ => ?_; have hf := avg_flip j (fun z => negMulLog (c z U)); have h1 : avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2) - negMulLog (c z U)) = avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2)) - avg (fun z => negMulLog (c z U)) := avg_sub _ _
      have h2 : avg (fun z => dPair (c z U) (c (fl z j) U)) = avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2)) - (avg (fun z => negMulLog (c z U)) + avg (fun z => negMulLog (c (fl z j) U))) / 2 := by
        unfold dPair; rw [avg_sub, show (fun z => (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) = fun z => (1 / 2) * (negMulLog (c z U) + negMulLog (c (fl z j) U)) from funext fun _ => by ring, avg_const_mul, avg_add]; ring
      rw [h1, h2, hf]; ring
    rw [hrew]; refine avg_mono fun z => ?_; obtain ⟨htz, hPz⟩ := hlaw z; have hPz' := (hlaw (fl z j)).2; rw [hP_fl] at hPz'; set S := Finset.univ.filter fun U : Finset (Fin n) => j ∉ U; let wU (U : Finset (Fin n)) := (c z U + c (fl z j) U) / 2; let qU (U : Finset (Fin n)) := (h z U - h (fl z j) U) ^ 2 / (2 * (c z U + c (fl z j) U)); have hsum_w : ∑ U ∈ S, wU U = P z := by dsimp [wU]; rw [← Finset.sum_div, Finset.sum_add_distrib, ← hPz, ← hPz']; ring
    have hsum_wq : ∑ U ∈ S, wU U * qU U = (P z - t) / 2 := by
      have hpt : ∀ U ∈ S, wU U * qU U = (c z U + c (fl z j) U - 2 * (h z U * h (fl z j) U)) / 4 := fun U _ => by
        dsimp [wU, qU, c]; rcases (add_nonneg (sq_nonneg (h z U)) (sq_nonneg (h (fl z j) U))).eq_or_lt with h0 | hp
        · have h1 : h z U = 0 := (by nlinarith [sq_nonneg (h z U), sq_nonneg (h (fl z j) U)]); have h2 : h (fl z j) U = 0 := (by nlinarith [sq_nonneg (h z U), sq_nonneg (h (fl z j) U)]); rw [h1, h2]; ring
        · field_simp [hp.ne']; ring
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hPz, ← hPz', htz]; ring
    have hsum_dp : ∑ U ∈ S, dPair (c z U) (c (fl z j) U) = ∑ U ∈ S, wU U * gphi (qU U) := Finset.sum_congr rfl fun U _ => (by dsimp [wU, qU, c]; exact dPair_sq_eq_gphi _ _); rw [hsum_dp]; have hP0 : 0 ≤ P z := (abs_nonneg t).trans (hP_ge_abs z).1
    rcases hP0.eq_or_lt with hPz0 | hPz_pos
    · have hw0 : ∀ U ∈ S, wU U = 0 := fun U hU => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by dsimp [wU, c]; positivity).mp (hsum_w.trans hPz0.symm) U hU; rw [Finset.sum_eq_zero fun U hU => (by rw [hw0 U hU, zero_mul])]; simp [f, ← hPz0]
    · have hj := concave_weighted_sum_le gphi_concaveOn S wU qU (fun _ _ => by dsimp [wU, c]; positivity)
        (fun U _ => ⟨by dsimp [qU, c]; positivity, by
          dsimp [qU, c]; rcases (add_nonneg (sq_nonneg (h z U)) (sq_nonneg (h (fl z j) U))).eq_or_lt with h0 | hp
          · rw [← h0, mul_zero, div_zero]; exact zero_le_one
          · rw [div_le_one (by linarith)]; nlinarith [sq_nonneg (h z U + h (fl z j) U)]⟩)
        (by rwa [hsum_w])
      rw [hsum_w, hsum_wq] at hj; refine hj.trans_eq ?_; dsimp [f, gphi]; have harg : 2 * √((P z - t) / 2 / P z - ((P z - t) / 2 / P z) ^ 2) = √(1 - (t / P z) ^ 2) := (by rw [show (2 : ℝ) = √4 by norm_num, ← sqrt_mul (by norm_num)]; congr 1; field_simp [hPz_pos.ne']; ring); rw [harg]
  have havg_P : avg P = (1 + t ^ 2) / 2 := by
    dsimp [P]; rw [show (fun z => (1 + avg fun x => E x * E (x ∆ z)) / 2) = fun z => (1 / 2) + (1 / 2) * avg (fun x => E x * E (x ∆ z)) from funext fun _ => by ring, avg_add, avg_const, avg_const_mul]; have hcorr : avg (fun z => avg fun x => E x * E (x ∆ z)) = avg E ^ 2 := by
      have hinner : ∀ x : Fin n → Bool, ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * (E x * E (x ∆ z))) = (2 : ℝ)⁻¹ ^ n * (E x * avg E) := fun x => by
        have h1 : ∀ z, (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * (E x * E (x ∆ z))) = ((2 : ℝ)⁻¹ ^ n * E x) * ((2 : ℝ)⁻¹ ^ n * E (x ∆ z)) := fun _ => (by ring); simp_rw [h1]; rw [← Finset.mul_sum, ← Finset.mul_sum]; have h2 : (2 : ℝ)⁻¹ ^ n * ∑ z, E (x ∆ z) = avg E := by
          have := avg_symmDiff x E; unfold avg at this; rw [show (fun z => E (x ∆ z)) = fun z => E (z ∆ x) from funext fun z => by rw [symmDiff_comm]]; exact this
        rw [h2]; ring
      calc avg (fun z => avg fun x => E x * E (x ∆ z))
          = ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * ((2 : ℝ)⁻¹ ^ n * (E x * E (x ∆ z))) := by unfold avg; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ x : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * (E x * avg E) := Finset.sum_congr rfl fun x _ => hinner x
        _ = avg E ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul]; unfold avg; ring
    have havgE : avg E = t := (by dsimp [E, t]; rw [show (fun x => a x * a (fl x j)) = fun x => 1 - 2 * di a j x ^ 2 from funext (hprod_di a hbool), avg_sub, avg_const, avg_const_mul, avg_di_sq_eq_infC]); rw [hcorr, havgE]; ring
  have hconc_f : ConcaveOn ℝ (Set.Icc |t| 1) f := by
    by_cases ht0 : t = 0
    · have hfn : f = fun P => P * log 2 := funext fun P => (by dsimp [f]; rw [ht0]; simp only [zero_div, zero_pow (by norm_num : 2 ≠ 0), sub_zero, sqrt_one, psi, negMulLog]; norm_num); rw [hfn]; exact ⟨convex_Icc _ _, fun x _ y _ p q _ _ _ => by simp only [smul_eq_mul]; linarith⟩
    · have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have ht_le1 : |t| ≤ 1 := (hP_ge_abs (fun _ => false)).1.trans (hP_ge_abs (fun _ => false)).2; let s (P : ℝ) := √(1 - (t / P) ^ 2); let df (P : ℝ) := psi (s P) + ((1 - s P ^ 2) / s P) * artanh (s P); have hcont : ContinuousOn f (Set.Icc |t| 1) := by
        have hpsi_c : Continuous psi := by have hfn : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := funext fun u => (by unfold psi negMulLog; ring); rw [hfn]; exact ((continuous_mul_log.comp (continuous_const.add continuous_id)).add (continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2
        have hs_c : ContinuousOn s (Set.Icc |t| 1) := continuous_sqrt.continuousOn.comp (continuousOn_const.sub ((continuousOn_const.div continuousOn_id fun P hP => (lt_of_lt_of_le ht_pos hP.1).ne').pow 2)) fun _ _ => Set.mem_univ _; exact continuousOn_id.mul (hpsi_c.continuousOn.comp hs_c fun _ _ => Set.mem_univ _)
      have hs_Ioo : ∀ P ∈ Set.Ioo |t| 1, 0 < s P ∧ s P < 1 ∧ 0 < 1 - (t / P) ^ 2 := fun P hP => by
        have hPp : 0 < P := lt_trans ht_pos hP.1; have hrad : 0 < 1 - (t / P) ^ 2 := (by rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos hPp)]; rw [← sq_abs t]; exact sq_lt_sq' (by linarith) hP.1); have hs0 : 0 < s P := sqrt_pos.mpr hrad; have hs1 : s P < 1 := (by have htp : 0 < (t / P) ^ 2 := sq_pos_of_ne_zero (div_ne_zero ht0 hPp.ne'); have : s P ^ 2 < 1 ^ 2 := (by rw [sq_sqrt hrad.le]; linarith); nlinarith); exact ⟨hs0, hs1, hrad⟩
      have hdf : ∀ P ∈ Set.Ioo |t| 1, HasDerivAt f (df P) P := fun P hP => by
        obtain ⟨hs0, hs1, hrad⟩ := hs_Ioo P hP; have hPp : 0 < P := lt_trans ht_pos hP.1; have hd_rat : HasDerivAt (fun x => 1 - (t / x) ^ 2) (2 * t ^ 2 / P ^ 3) P := by have h1 : HasDerivAt (fun x => t / x) (-t / P ^ 2) P := ((hasDerivAt_const P t).fun_div (hasDerivAt_id' P) hPp.ne').congr_deriv (by ring); exact ((hasDerivAt_const P (1 : ℝ)).fun_sub (h1.pow 2)).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hPp.ne']; ring)
        have hd_s : HasDerivAt s ((1 - s P ^ 2) / (P * s P)) P := (hd_rat.sqrt hrad.ne').congr_deriv (by
          have h1s : 1 - s P ^ 2 = (t / P) ^ 2 := by rw [sq_sqrt hrad.le]; ring
          change 2 * t ^ 2 / P ^ 3 / (2 * s P) = (1 - s P ^ 2) / (P * s P); rw [h1s]; field_simp [hPp.ne', hs0.ne'])
        have hd_psi : HasDerivAt (fun x => psi (s x)) (artanh (s P) * ((1 - s P ^ 2) / (P * s P))) P := (hasDerivAt_psi (by linarith) (by linarith)).comp P hd_s; exact ((hasDerivAt_id' P).fun_mul hd_psi).congr_deriv (by dsimp [df]; field_simp [hPp.ne', hs0.ne'])
      have hanti : AntitoneOn df (Set.Ioo |t| 1) := by
        let G (u : ℝ) := psi u + ((1 - u ^ 2) / u) * artanh u; have hG_anti : AntitoneOn G (Set.Ioo 0 1) := by
          have hdG : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G ((u - artanh u) / u ^ 2) u := fun u hu => by
            have hd1 := hasDerivAt_psi (s := u) (by linarith [hu.1]) (by linarith [hu.2]); have hd2 : HasDerivAt (fun x => (1 - x ^ 2) / x) (-(1 + u ^ 2) / u ^ 2) u := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).fun_div (hasDerivAt_id' u) hu.1.ne').congr_deriv (by field_simp [hu.1.ne']; ring); have hd3 := hasDerivAt_artanh (s := u) (by linarith [hu.1]) (by linarith [hu.2])
            exact (hd1.fun_add (hd2.fun_mul hd3)).congr_deriv (by have h1u : 1 - u ^ 2 ≠ 0 := (by nlinarith [hu.1, hu.2]); field_simp [hu.1.ne', h1u]; ring)
          refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) (fun u hu => (hdG u hu).continuousAt.continuousWithinAt)
            (fun u hu => (hdG u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => by rw [interior_Ioo] at hu; rw [(hdG u hu).deriv]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [artanh_gt_self hu.1 hu.2]) (sq_nonneg _)
        intro P1 hP1 P2 hP2 h12
        have hs_le : s P1 ≤ s P2 := sqrt_le_sqrt (by
          have hP1p : 0 < P1 := lt_trans ht_pos hP1.1; have hP2p : 0 < P2 := lt_trans ht_pos hP2.1; have : (t / P2) ^ 2 ≤ (t / P1) ^ 2 := by rw [div_pow, div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hP1p) (sq_le_sq' (by linarith) h12)
          linarith)
        exact hG_anti ⟨(hs_Ioo P1 hP1).1, (hs_Ioo P1 hP1).2.1⟩ ⟨(hs_Ioo P2 hP2).1, (hs_Ioo P2 hP2).2.1⟩ hs_le
      exact concaveOn_Icc_of_antitoneOn_deriv ht_le1 hcont hdf hanti
  have hstep2 : avg (f ∘ P) ≤ f ((1 + t ^ 2) / 2) := by
    have hsum1 : ∑ _ : Fin n → Bool, (2 : ℝ)⁻¹ ^ n = 1 := (by rw [show ∑ _ : Fin n → Bool, (2 : ℝ)⁻¹ ^ n = avg (n := n) (fun _ => (1 : ℝ)) by unfold avg; simp, avg_const]); have hj := concave_weighted_sum_le hconc_f Finset.univ (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) P (fun _ _ => by positivity) (fun z _ => hP_ge_abs z) (by rw [hsum1]; exact zero_lt_one); rw [hsum1, one_mul, div_one] at hj
    have hl : ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * f (P z) = avg (f ∘ P) := (by unfold avg; rw [Finset.mul_sum]; rfl); have hr : ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * P z = avg P := (by unfold avg; rw [Finset.mul_sum]); rw [hl, hr, havg_P] at hj; exact hj
  exact ⟨hstep1, hstep2, hlaw⟩
/-! ### Part 3: Theorem 3 (`P69-A1a` — 2-Parity Merged-Influence, Coset Entropy Drop, & Sharp `φ_1`-Potential Drop) -/
private lemma thm3_phi_drop_core {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) (h1 : x + y + z ≤ 1) : let φ1 (u : ℝ) := u + negMulLog u / (2 * log 2)
    x + z ≤ φ1 (x + z) + φ1 (y + z) - φ1 (x + y) := by
  intro φ1; have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hφ1_conc : ConcaveOn ℝ (Set.Ici 0) φ1 := ⟨convex_Ici 0, fun u hu v hv p q hp hq hpq => by
    have h := Real.concaveOn_negMulLog.2 hu hv hp hq hpq; simp only [smul_eq_mul, φ1] at h ⊢; have hd := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * log 2)
    linarith [show p * (u + negMulLog u / (2 * log 2)) + q * (v + negMulLog v / (2 * log 2)) = p * u + q * v + (p * negMulLog u + q * negMulLog v) / (2 * log 2) by ring]⟩
  let F (w : ℝ) := φ1 (x + w) + φ1 (y + w) - φ1 (x + y) - (x + w)
  have hF_conc : ConcaveOn ℝ (Set.Icc 0 (1 - y)) F := ⟨convex_Icc _ _, fun w1 hw1 w2 hw2 p q hp hq hpq => by
    have h1' := hφ1_conc.2 (x := x + w1) (y := x + w2) (Set.mem_Ici.mpr (by linarith only [hx, hw1.1])) (Set.mem_Ici.mpr (by linarith only [hx, hw2.1])) hp hq hpq; have h2' := hφ1_conc.2 (x := y + w1) (y := y + w2) (Set.mem_Ici.mpr (by linarith only [hx, hxy, hw1.1])) (Set.mem_Ici.mpr (by linarith only [hx, hxy, hw2.1])) hp hq hpq; simp only [smul_eq_mul, F] at h1' h2' ⊢; rw [show p * (x + w1) + q * (x + w2) = x + (p * w1 + q * w2) by linear_combination x * hpq] at h1'
    rw [show p * (y + w1) + q * (y + w2) = y + (p * w1 + q * w2) by linear_combination y * hpq] at h2'
    linear_combination h1' + h2' - (φ1 (x + y) + x) * hpq⟩
  have hF0 : 0 ≤ F 0 := by
    dsimp [F, φ1]; simp only [add_zero]; rcases (add_nonneg hx (hx.trans hxy)).eq_or_lt with hxy0 | hxy_pos
    · have hx0 : x = 0 := (by linarith only [hx, hxy, hxy0]); have hy0 : y = 0 := (by linarith only [hx, hxy, hxy0]); simp [hx0, hy0]
    · set u0 := x / (x + y); have hu0_nn : 0 ≤ u0 := div_nonneg hx hxy_pos.le
      have hu0_half : u0 ≤ 1 / 2 := (by dsimp [u0]; rw [div_le_iff₀ hxy_pos]; linarith only [hxy]); have hh2_ge : 2 * log 2 * u0 ≤ h2 u0 := by
        have hc := h2_concaveOn.2 (x := (0 : ℝ)) (y := (1 / 2 : ℝ)) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (show 0 ≤ 1 - 2 * u0 by linarith only [hu0_half]) (show 0 ≤ 2 * u0 by linarith only [hu0_nn]) (by ring); have h0 : h2 0 = 0 := (by simp [h2]); have hh : h2 (1 / 2) = log 2 := (by unfold h2 negMulLog; norm_num; rw [one_div, log_inv]; ring); simp only [smul_eq_mul, mul_zero, zero_add, h0, hh] at hc
        rw [show 2 * u0 * (1 / 2) = u0 by ring] at hc; linarith only [hc]
      have hrew : negMulLog x + negMulLog y - negMulLog (x + y) = (x + y) * h2 u0 := by
        have hx_eq : (x + y) * u0 = x := (by dsimp [u0]; exact mul_div_cancel₀ x hxy_pos.ne'); have hy_eq : (x + y) * (1 - u0) = y := by rw [mul_sub, mul_one, hx_eq]; ring
        calc negMulLog x + negMulLog y - negMulLog (x + y)
            = negMulLog ((x + y) * u0) + negMulLog ((x + y) * (1 - u0)) - negMulLog (x + y) := by rw [hx_eq, hy_eq]
          _ = (x + y) * h2 u0 := by rw [negMulLog_mul_pos hxy_pos hu0_nn, negMulLog_mul_pos hxy_pos (by linarith only [hu0_half])]; unfold h2 negMulLog; ring
      have hm := mul_le_mul_of_nonneg_left hh2_ge hxy_pos.le; rw [show (x + y) * (2 * log 2 * u0) = 2 * log 2 * x by dsimp [u0]; rw [mul_left_comm, mul_div_cancel₀ x hxy_pos.ne']] at hm; have hd := div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 * log 2); rw [show 2 * log 2 * x / (2 * log 2) = x by field_simp [hlog2.ne']] at hd; rw [← hrew] at hd
      linarith only [hd, show (negMulLog x + negMulLog y - negMulLog (x + y)) / (2 * log 2) = negMulLog x / (2 * log 2) + negMulLog y / (2 * log 2) - negMulLog (x + y) / (2 * log 2) by ring]
  have hF1 : 0 ≤ F (1 - y) := by
    dsimp [F, φ1]; rw [show y + (1 - y) = 1 by ring, negMulLog_one, zero_div, add_zero]; have h1_ge : 0 ≤ negMulLog (x + (1 - y)) := by
      rcases (show 0 ≤ x + (1 - y) by linarith only [hx, h1, hz]).eq_or_lt with h0 | hp
      · rw [← h0, negMulLog_zero]
      · unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le (by linarith only [hxy])))
    have h2log2 : 1 ≤ 2 * log 2 := (by have he : exp 1 < 4 := (by linarith only [Real.exp_one_lt_d9]); have := log_lt_log (exp_pos 1) he; rw [log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at this; push_cast at this; linarith only [this]); have hnml_le : negMulLog (x + y) ≤ 1 - (x + y) := by
      rcases (add_nonneg hx (hx.trans hxy)).eq_or_lt with h0 | hp
      · rw [← h0, negMulLog_zero]; linarith only [h1, hz]
      · have hl := log_le_sub_one_of_pos (one_div_pos.mpr hp); rw [one_div, log_inv] at hl; have hm := mul_le_mul_of_nonneg_left hl hp.le; unfold negMulLog; rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one] at hm; linarith only [hm]
    have hdiv : negMulLog (x + y) / (2 * log 2) ≤ 1 - (x + y) := (by rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * log 2)]; nlinarith only [hnml_le, h2log2, show 0 ≤ 1 - (x + y) by linarith only [h1, hz]]); have h1_div : 0 ≤ negMulLog (x + (1 - y)) / (2 * log 2) := div_nonneg h1_ge (by positivity); linarith only [hdiv, h1_div]
  have hFz : 0 ≤ F z := by
    rcases (show 0 ≤ 1 - y by linarith only [hx, hz, h1]).eq_or_lt with h1y0 | h1yp
    · have hz0 : z = 0 := (by linarith only [hx, hz, h1, h1y0]); rw [hz0]; exact hF0
    · set lam := z / (1 - y)
      have hlam0 : 0 ≤ lam := div_nonneg hz h1yp.le; have hlam1 : 0 ≤ 1 - lam := (by dsimp [lam]; rw [sub_nonneg, div_le_one h1yp]; linarith only [hx, h1]); have hc := hF_conc.2 ⟨le_rfl, h1yp.le⟩ ⟨h1yp.le, le_rfl⟩ hlam1 hlam0 (by ring); have hcomb : (1 - lam) • (0 : ℝ) + lam • (1 - y) = z := (by change (1 - lam) * 0 + lam * (1 - y) = z; rw [mul_zero, zero_add]; exact div_mul_cancel₀ z h1yp.ne'); rw [hcomb] at hc; simp only [smul_eq_mul] at hc
      exact le_trans (add_nonneg (mul_nonneg hlam1 hF0) (mul_nonneg hlam0 hF1)) hc
  dsimp [F] at hFz; linarith only [hFz]
private theorem thm3_two_parity {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha : avg (fun x => a x ^ 2) = 1) (i j : Fin n) (hij : i ≠ j) : let p S := fh a S ^ 2; let t (b : Bool) (x : Fin n → Bool) := a (update x i (xor (x j) b))
    let Y := ∑ U with i ∉ U, p U ⊓ p (U ∆ {i, j}); let v := infC a i ⊓ infC a j; let Φ (g : (Fin n → Bool) → ℝ) := (∑ k, infC g k) + ∑ k, negMulLog (infC g k) / 2 / log 2
    (∑ b : Bool, infC (t b) j / 2 = infC a i + infC a j - 2 * ∑ U with i ∈ U ∧ j ∈ U, p U) ∧
    (entF a - ∑ b : Bool, entF (t b) / 2 ≤ negMulLog Y + negMulLog (1 - Y) + gphi Y) ∧
    (Y ≤ v) ∧ (v ≤ Φ a - ∑ b : Bool, Φ (t b) / 2) := by
  intro p t Y v Φ; have hparse1 : ∑ S : Finset (Fin n), p S = 1 := (by dsimp [p]; rw [parseval, ha]); have hchi_upd : ∀ (S : Finset (Fin n)) (x : Fin n → Bool) (b : Bool), chi S (update x i (xor (x j) b)) = if i ∈ S then sgn b * chi (S ∆ {i, j}) x else chi S x := fun S x b => by
    by_cases hi : i ∈ S
    · rw [if_pos hi]; unfold chi; rw [← Finset.mul_prod_erase S _ hi, Function.update_self, sgn_xor]
      rw [Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]; have hprod_sd : sgn (x j) * ∏ k ∈ S.erase i, sgn (x k) = ∏ k ∈ S ∆ {i, j}, sgn (x k) := by
        by_cases hj : j ∈ S
        · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          have hsd : S ∆ {i, j} = (S.erase i).erase j := by ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [Finset.mem_symmDiff, hki, hkj, hi, hj, hij, hij.symm]
          rw [← Finset.mul_prod_erase (S.erase i) _ hj', ← mul_assoc, ← sq, sgn_sq, one_mul, hsd]
        · have hj' : j ∉ S.erase i := fun hm => hj (Finset.mem_erase.mp hm).2
          have hsd : S ∆ {i, j} = insert j (S.erase i) := by ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [Finset.mem_symmDiff, hki, hkj, hi, hj, hij, hij.symm]
          rw [hsd, Finset.prod_insert hj']
      rw [mul_comm (sgn (x j)), mul_assoc, hprod_sd]
    · rw [if_neg hi]; unfold chi; exact Finset.prod_congr rfl fun k hk => by simp [ne_of_mem_of_not_mem hk hi]
  have hfh_par : ∀ (b : Bool) (T : Finset (Fin n)), fh (t b) T = if i ∈ T then 0 else fh a T + sgn b * fh a (T ∆ {i, j}) := fun b T => by
    have hexp : ∀ x, t b x * chi T x = ∑ S : Finset (Fin n), fh a S * ((if i ∈ S then sgn b * chi (S ∆ {i, j}) x else chi S x) * chi T x) := fun x => by
      dsimp [t]; conv_lhs => rw [fourier_inversion a (update x i (xor (x j) b))]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => by rw [hchi_upd S x b]; ring
    change avg (fun x => t b x * chi T x) = _; simp_rw [hexp]; rw [avg_sum]; have hS : ∀ S : Finset (Fin n), avg (fun x => fh a S * ((if i ∈ S then sgn b * chi (S ∆ {i, j}) x else chi S x) * chi T x)) = if i ∈ S then (if S ∆ {i, j} = T then sgn b * fh a S else 0) else (if S = T then fh a S else 0) := fun S => by
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]; simp_rw [if_pos hiS]; rw [show (fun x => fh a S * (sgn b * chi (S ∆ {i, j}) x * chi T x)) = fun x => (sgn b * fh a S) * (chi (S ∆ {i, j}) x * chi T x) from funext fun _ => by ring, avg_const_mul, avg_chi_mul_chi]; split_ifs <;> ring
      · rw [if_neg hiS]; simp_rw [if_neg hiS]; rw [avg_const_mul, avg_chi_mul_chi]; split_ifs <;> ring
    simp_rw [hS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S)]; have hp1 : ∑ S with i ∈ S, (if i ∈ S then (if S ∆ {i, j} = T then sgn b * fh a S else 0) else (if S = T then fh a S else 0)) = if i ∈ T then 0 else sgn b * fh a (T ∆ {i, j}) := by
      rw [Finset.sum_congr rfl fun S hS => if_pos (Finset.mem_filter.mp hS).2]; by_cases hiT : i ∈ T
      · rw [if_pos hiT]; exact Finset.sum_eq_zero fun S hS => if_neg fun e => by have := e ▸ hiT; simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hS).2] at this
      · rw [if_neg hiT, Finset.sum_eq_single (T ∆ {i, j})]
        · simp
        · intro S _ hne; exact if_neg fun e => hne (by have := congrArg (· ∆ {i, j}) e; simpa using this)
        · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hiT]⟩)).elim
    have hp2 : ∑ S with i ∉ S, (if i ∈ S then (if S ∆ {i, j} = T then sgn b * fh a S else 0) else (if S = T then fh a S else 0)) = if i ∈ T then 0 else fh a T := by
      rw [Finset.sum_congr rfl fun S hS => if_neg (Finset.mem_filter.mp hS).2]; by_cases hiT : i ∈ T
      · rw [if_pos hiT]; exact Finset.sum_eq_zero fun S hS => if_neg fun (e : S = T) => (Finset.mem_filter.mp hS).2 (e.symm ▸ hiT)
      · rw [if_neg hiT, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hiT⟩)]
    rw [hp1, hp2]; by_cases hiT : i ∈ T <;> simp [hiT, add_comm]
  have havg_sq : ∀ T : Finset (Fin n), (fh (t false) T ^ 2 + fh (t true) T ^ 2) / 2 = if i ∈ T then 0 else p T + p (T ∆ {i, j}) := fun T => by rw [hfh_par false T, hfh_par true T]; dsimp [p]; by_cases hiT : i ∈ T <;> simp [hiT, sgn]; ring
  have hinf_i : ∀ b : Bool, infC (t b) i = 0 := fun b => Finset.sum_eq_zero fun T hT => (by rw [hfh_par b T, if_pos (Finset.mem_filter.mp hT).2]; ring); have hinf_other : ∀ k : Fin n, k ≠ i → k ≠ j → ∑ b : Bool, infC (t b) k / 2 = infC a k := fun k hki hkj => by
    rw [Fintype.sum_bool, ← add_div]; unfold infC; rw [← Finset.sum_add_distrib, Finset.sum_div]; rw [Finset.sum_congr rfl fun T _ => by rw [add_comm, havg_sq T], Finset.sum_filter]
    have hsplit : ∑ T : Finset (Fin n), (if k ∈ T then (if i ∈ T then (0 : ℝ) else p T + p (T ∆ {i, j})) else 0) = (∑ T with k ∈ T ∧ i ∉ T, p T) + ∑ T with k ∈ T ∧ i ∉ T, p (T ∆ {i, j}) := by rw [← Finset.sum_add_distrib, Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ => ?_; by_cases hk : k ∈ T <;> by_cases hi : i ∈ T <;> simp [hk, hi]
    rw [hsplit]; have hbij : ∑ T with k ∈ T ∧ i ∉ T, p (T ∆ {i, j}) = ∑ S with k ∈ S ∧ i ∈ S, p S := Finset.sum_bij (fun T _ => T ∆ {i, j}) (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases (Finset.mem_filter.mp hT).2 with ⟨hk, hi⟩; simp [Finset.mem_symmDiff, hk, hi, hki, hkj]⟩)
        (fun _ _ _ _ e => by have := congrArg (· ∆ {i, j}) e; simpa using this)
        (fun S hS => ⟨S ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases (Finset.mem_filter.mp hS).2 with ⟨hk, hi⟩; simp [Finset.mem_symmDiff, hk, hi, hki, hkj]⟩, by simp⟩) (fun _ _ => rfl)
    rw [hbij, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by by_cases hk : k ∈ S <;> by_cases hi : i ∈ S <;> simp [hk, hi, p]
  have hinf_j : ∑ b : Bool, infC (t b) j / 2 = infC a i + infC a j - 2 * ∑ U with i ∈ U ∧ j ∈ U, p U := by
    rw [Fintype.sum_bool, ← add_div]; unfold infC; rw [← Finset.sum_add_distrib, Finset.sum_div]; rw [Finset.sum_congr rfl fun T _ => by rw [add_comm, havg_sq T], Finset.sum_filter]
    have hsplit : ∑ T : Finset (Fin n), (if j ∈ T then (if i ∈ T then (0 : ℝ) else p T + p (T ∆ {i, j})) else 0) = (∑ T with j ∈ T ∧ i ∉ T, p T) + ∑ T with j ∈ T ∧ i ∉ T, p (T ∆ {i, j}) := by rw [← Finset.sum_add_distrib, Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ => ?_; by_cases hj : j ∈ T <;> by_cases hi : i ∈ T <;> simp [hj, hi]
    rw [hsplit]; have hbij : ∑ T with j ∈ T ∧ i ∉ T, p (T ∆ {i, j}) = ∑ S with i ∈ S ∧ j ∉ S, p S := Finset.sum_bij (fun T _ => T ∆ {i, j}) (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases (Finset.mem_filter.mp hT).2 with ⟨hj, hi⟩; simp [Finset.mem_symmDiff, hj, hi, hij, hij.symm]⟩)
        (fun _ _ _ _ e => by have := congrArg (· ∆ {i, j}) e; simpa using this)
        (fun S hS => ⟨S ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases (Finset.mem_filter.mp hS).2 with ⟨hi, hj⟩; simp [Finset.mem_symmDiff, hi, hj, hij, hij.symm]⟩, by simp⟩) (fun _ _ => rfl)
    rw [hbij]; have h1 : (∑ S with i ∈ S ∧ j ∉ S, p S) + (∑ S with i ∈ S ∧ j ∈ S, p S) = ∑ S with i ∈ S, p S := by
      simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    have h2 : (∑ S with j ∈ S ∧ i ∉ S, p S) + (∑ S with i ∈ S ∧ j ∈ S, p S) = ∑ S with j ∈ S, p S := by
      simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    dsimp [p] at h1 h2 ⊢; linarith
  have hent_drop : entF a - ∑ b : Bool, entF (t b) / 2 ≤ negMulLog Y + negMulLog (1 - Y) + gphi Y := by
    have hpair_vfn : ∀ x y : ℝ, negMulLog (x ^ 2) + negMulLog (y ^ 2) - (negMulLog ((x + y) ^ 2) + negMulLog ((x - y) ^ 2)) / 2 = (x ^ 2 + y ^ 2) * vfn ((x ^ 2 ⊓ y ^ 2) / (x ^ 2 + y ^ 2)) := fun x y => by
      set r := x ^ 2 + y ^ 2; rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with hr0 | hrp
      · have hx : x = 0 := (by nlinarith [sq_nonneg x, sq_nonneg y]); have hy : y = 0 := (by nlinarith [sq_nonneg x, sq_nonneg y]); simp [r, hx, hy, negMulLog]
      · have h1 : negMulLog (x ^ 2) + negMulLog (y ^ 2) - negMulLog r = r * h2 (y ^ 2 / r) := by
          have hx_eq : r * (1 - y ^ 2 / r) = x ^ 2 := (by rw [mul_sub, mul_one, mul_div_cancel₀ _ hrp.ne']; dsimp [r]; ring); have hy_eq : r * (y ^ 2 / r) = y ^ 2 := mul_div_cancel₀ _ hrp.ne'
          calc negMulLog (x ^ 2) + negMulLog (y ^ 2) - negMulLog r
              = negMulLog (r * (1 - y ^ 2 / r)) + negMulLog (r * (y ^ 2 / r)) - negMulLog r := by rw [hx_eq, hy_eq]
            _ = r * h2 (y ^ 2 / r) := by rw [negMulLog_mul_pos hrp (by rw [sub_nonneg, div_le_one hrp]; linarith [sq_nonneg x]), negMulLog_mul_pos hrp (by positivity)]; unfold h2 negMulLog; ring
        have h2' := pair_ent_eq_gphi x y; have hsym : vfn ((x ^ 2 ⊓ y ^ 2) / r) = vfn (y ^ 2 / r) := by
          rcases le_total (x ^ 2) (y ^ 2) with hxy | hyx
          · rw [inf_eq_left.mpr hxy, show x ^ 2 / r = 1 - y ^ 2 / r by dsimp [r]; field_simp [hrp.ne']; ring]; unfold vfn h2 gphi; rw [sub_sub_cancel]; congr 1; ring; congr 3; ring
          · rw [inf_eq_right.mpr hyx]
        rw [hsym]; unfold vfn; linarith
    have hlhs : entF a - ∑ b : Bool, entF (t b) / 2 = ∑ U with i ∉ U, (p U + p (U ∆ {i, j})) * vfn ((p U ⊓ p (U ∆ {i, j})) / (p U + p (U ∆ {i, j}))) := by
      have ha_split : entF a = ∑ U with i ∉ U, (negMulLog (p U) + negMulLog (p (U ∆ {i, j}))) := by
        unfold entF; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S), Finset.sum_add_distrib]; congr 1; simp only [not_not]; exact Finset.sum_bij (fun S _ => S ∆ {i, j}) (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hS).2]⟩)
          (fun _ _ _ _ e => by have := congrArg (· ∆ {i, j}) e; simpa using this)
          (fun U hU => ⟨U ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hU).2]⟩, by simp⟩) (fun _ _ => by simp [p])
      have ht_split : ∑ b : Bool, entF (t b) / 2 = ∑ U with i ∉ U, (negMulLog ((fh a U + fh a (U ∆ {i, j})) ^ 2) + negMulLog ((fh a U - fh a (U ∆ {i, j})) ^ 2)) / 2 := by rw [Fintype.sum_bool, ← add_div]; unfold entF; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]; refine Finset.sum_congr rfl fun U _ => ?_; rw [hfh_par false U, hfh_par true U]; by_cases hiU : i ∈ U <;> simp [hiU, sgn, sub_eq_add_neg]; ring
      rw [ha_split, ht_split, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun U _ => hpair_vfn (fh a U) (fh a (U ∆ {i, j}))
    rw [hlhs]; set S := Finset.univ.filter fun U : Finset (Fin n) => i ∉ U; have hsum_w : ∑ U ∈ S, (p U + p (U ∆ {i, j})) = 1 := by
      rw [← hparse1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => i ∉ U), Finset.sum_add_distrib]; congr 1; simp only [not_not]; exact Finset.sum_bij (fun U _ => U ∆ {i, j}) (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hU).2]⟩)
        (fun _ _ _ _ e => by have := congrArg (· ∆ {i, j}) e; simpa using this)
        (fun T hT => ⟨T ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hT).2]⟩, by simp⟩) (fun _ _ => by simp)
    have hsum_wq : ∑ U ∈ S, (p U + p (U ∆ {i, j})) * ((p U ⊓ p (U ∆ {i, j})) / (p U + p (U ∆ {i, j}))) = Y := by
      refine Finset.sum_congr rfl fun U _ => ?_
      rcases (add_nonneg (sq_nonneg (fh a U)) (sq_nonneg (fh a (U ∆ {i, j})))).eq_or_lt with h0 | hp
      · have h1 : p U = 0 := (by dsimp [p]; nlinarith [sq_nonneg (fh a U), sq_nonneg (fh a (U ∆ {i, j}))]); have h2 : p (U ∆ {i, j}) = 0 := (by dsimp [p]; nlinarith [sq_nonneg (fh a U), sq_nonneg (fh a (U ∆ {i, j}))]); rw [h1, h2]; simp
      · exact mul_div_cancel₀ _ hp.ne'
    have hj := concave_weighted_sum_le vfn_concaveOn S (fun U => p U + p (U ∆ {i, j})) (fun U => (p U ⊓ p (U ∆ {i, j})) / (p U + p (U ∆ {i, j})))
      (fun U _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun U _ => ⟨div_nonneg (le_inf (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _)), by
        rcases (add_nonneg (sq_nonneg (fh a U)) (sq_nonneg (fh a (U ∆ {i, j})))).eq_or_lt with h0 | hp
        · rw [← h0, div_zero]; exact zero_le_one
        · rw [div_le_one hp]; exact (inf_le_left).trans (by linarith [sq_nonneg (fh a (U ∆ {i, j}))])⟩)
      (by rw [hsum_w]; exact zero_lt_one)
    rw [hsum_w, hsum_wq, one_mul, div_one] at hj; exact hj
  have hY_le_v : Y ≤ v := by
    refine le_inf ?_ ?_
    · calc Y ≤ ∑ U with i ∉ U, p (U ∆ {i, j}) := Finset.sum_le_sum fun U _ => inf_le_right
        _ = infC a i := Finset.sum_bij (fun U _ => U ∆ {i, j}) (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hU).2]⟩)
            (fun _ _ _ _ e => by have := congrArg (· ∆ {i, j}) e; simpa using this)
            (fun S hS => ⟨S ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hS).2]⟩, by simp⟩) (fun _ _ => rfl)
    · calc Y ≤ ∑ U with i ∉ U, (if j ∈ U then p U else p (U ∆ {i, j})) := Finset.sum_le_sum fun U _ => by split_ifs; exact inf_le_left; exact inf_le_right
        _ = infC a j := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun U : Finset (Fin n) => i ∉ U) (fun U => j ∈ U)]; have h1 : ∑ U ∈ (Finset.univ.filter fun U : Finset (Fin n) => i ∉ U).filter (fun U => j ∈ U), (if j ∈ U then p U else p (U ∆ {i, j})) = ∑ U with j ∈ U ∧ i ∉ U, p U := by rw [Finset.sum_congr rfl fun U hU => if_pos (Finset.mem_filter.mp hU).2]; exact Finset.sum_congr (by ext U; simp [and_comm]) fun _ _ => rfl
          have h2 : ∑ U ∈ (Finset.univ.filter fun U : Finset (Fin n) => i ∉ U).filter (fun U => j ∉ U), (if j ∈ U then p U else p (U ∆ {i, j})) = ∑ S with j ∈ S ∧ i ∈ S, p S := by
            rw [Finset.sum_congr rfl fun U hU => if_neg (Finset.mem_filter.mp hU).2]; exact Finset.sum_bij (fun U _ => U ∆ {i, j}) (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_filter.mp hU; have := Finset.mem_filter.mp this.1; simp [Finset.mem_symmDiff, this.2, (Finset.mem_filter.mp hU).2]⟩)
              (fun _ _ _ _ e => by have := congrArg (· ∆ {i, j}) e; simpa using this)
              (fun S hS => ⟨S ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hS).2.2]⟩, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hS).2.1, hij.symm]⟩, by simp⟩) (fun _ _ => rfl)
          rw [h1, h2, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]; unfold infC; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by by_cases hj : j ∈ S <;> by_cases hi : i ∈ S <;> simp [hj, hi, p]
  have hPhi_drop : v ≤ Φ a - ∑ b : Bool, Φ (t b) / 2 := by
    have hlog2 : 0 < log 2 := log_pos one_lt_two; let φ1 (x : ℝ) := x + negMulLog x / (2 * log 2)
    have hφ1_conc : ConcaveOn ℝ (Set.Ici 0) φ1 := ⟨convex_Ici 0, fun x hx y hy p q hp hq hpq => by
      have h := Real.concaveOn_negMulLog.2 hx hy hp hq hpq; simp only [smul_eq_mul, φ1] at h ⊢; have hd := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * log 2)
      linarith [show p * (x + negMulLog x / (2 * log 2)) + q * (y + negMulLog y / (2 * log 2)) = p * x + q * y + (p * negMulLog x + q * negMulLog y) / (2 * log 2) by ring]⟩
    have hΦ_eq : ∀ g : (Fin n → Bool) → ℝ, Φ g = ∑ k : Fin n, φ1 (infC g k) := fun g => by
      dsimp [Φ, φ1]; rw [Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    have hinf_nn : ∀ (g : (Fin n → Bool) → ℝ) k, 0 ≤ infC g k := fun g k => Finset.sum_nonneg fun _ _ => sq_nonneg _; have hdiff_k : ∀ k : Fin n, φ1 (infC a k) - (φ1 (infC (t false) k) + φ1 (infC (t true) k)) / 2 ≥
        φ1 (infC a k) - φ1 ((infC (t false) k + infC (t true) k) / 2) := fun k => by
      have hc := hφ1_conc.2 (Set.mem_Ici.mpr (hinf_nn (t false) k)) (Set.mem_Ici.mpr (hinf_nn (t true) k)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num); simp only [smul_eq_mul] at hc; rw [show (1 / 2 : ℝ) * infC (t false) k + (1 / 2) * infC (t true) k = (infC (t false) k + infC (t true) k) / 2 by ring] at hc; linarith
    have hsplit_Φ : Φ a - ∑ b : Bool, Φ (t b) / 2 = ∑ k : Fin n, (φ1 (infC a k) - (φ1 (infC (t false) k) + φ1 (infC (t true) k)) / 2) := by
      rw [hΦ_eq a, Fintype.sum_bool, hΦ_eq (t false), hΦ_eq (t true), ← add_div, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit_Φ]; have hge_ij : φ1 (infC a i) + φ1 (infC a j) - φ1 (∑ b : Bool, infC (t b) j / 2) ≤ ∑ k : Fin n, (φ1 (infC a k) - (φ1 (infC (t false) k) + φ1 (infC (t true) k)) / 2) := by
      have hterm_other : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ φ1 (infC a k) - (φ1 (infC (t false) k) + φ1 (infC (t true) k)) / 2 := fun k hk => by have hkj : k ≠ j := (Finset.mem_erase.mp hk).1; have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1; have h1 := hdiff_k k; have h2 := hinf_other k hki hkj; rw [Fintype.sum_bool, ← add_div, add_comm] at h2; rw [h2] at h1; linarith
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_er]; have hrest := Finset.sum_nonneg hterm_other; have hi_term : φ1 (infC a i) - (φ1 (infC (t false) i) + φ1 (infC (t true) i)) / 2 = φ1 (infC a i) := by rw [hinf_i false, hinf_i true]; simp [φ1]
      have hj_term := hdiff_k j; rw [show (infC (t false) j + infC (t true) j) / 2 = ∑ b : Bool, infC (t b) j / 2 by rw [Fintype.sum_bool]; ring] at hj_term; linarith
    refine le_trans ?_ hge_ij; rw [hinf_j]
    set a' := ∑ S with i ∈ S ∧ j ∉ S, p S; set b' := ∑ S with j ∈ S ∧ i ∉ S, p S; set c' := ∑ S with i ∈ S ∧ j ∈ S, p S; have ha'_nn : 0 ≤ a' := Finset.sum_nonneg fun _ _ => sq_nonneg _; have hb'_nn : 0 ≤ b' := Finset.sum_nonneg fun _ _ => sq_nonneg _; have hc'_nn : 0 ≤ c' := Finset.sum_nonneg fun _ _ => sq_nonneg _; have hi_eq : infC a i = a' + c' := by
      dsimp [a', c', infC]; simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, p]
    have hj_eq : infC a j = b' + c' := by
      dsimp [b', c', infC]; simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, p]
    have habc_le1 : a' + b' + c' ≤ 1 := by
      rw [← hparse1]; dsimp [a', b', c']; simp_rw [Finset.sum_filter]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun S _ => by by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]; linarith [sq_nonneg (fh a S)]
    rw [hi_eq, hj_eq, show a' + c' + (b' + c') - 2 * c' = a' + b' by ring]
    rcases le_total a' b' with hab | hba
    · rw [show v = a' + c' by dsimp [v]; rw [hi_eq, hj_eq, inf_eq_left.mpr (by linarith)]]; exact thm3_phi_drop_core ha'_nn hab hc'_nn habc_le1
    · rw [show v = b' + c' by dsimp [v]; rw [hi_eq, hj_eq, inf_eq_right.mpr (by linarith)], add_comm (φ1 (a' + c')), add_comm a' b']; exact thm3_phi_drop_core hb'_nn hba hc'_nn (by linarith)
  exact ⟨hinf_j, hent_drop, hY_le_v, hPhi_drop⟩
/-! ### Part 4: Theorem 4 (`P69-A2b` Universal Degree-Entropy Lemma & `P69-1B(2)` Exact Discrete `ln n` Cancellation) & Final Assembly -/
private theorem thm4_degree_entropy {n : ℕ} (a : (Fin n → Bool) → ℝ) (hbool : ∀ x, a x ^ 2 = 1) : ∑ m ∈ Finset.Iic n, negMulLog (∑ U : Finset (Fin n) with m = U.card, fh a U ^ 2) ≤ (1 + 2 * log 2) * ∑ i : Fin n, infC a i := by
  have ha1 : avg (fun x => a x ^ 2) = 1 := (by rw [show (fun x => a x ^ 2) = fun _ => 1 from funext hbool, avg_const]); have hparse1 : ∑ S : Finset (Fin n), fh a S ^ 2 = 1 := (by rw [parseval, ha1]); let W (m : ℕ) := ∑ U : Finset (Fin n) with m = U.card, fh a U ^ 2; have hW_nn : ∀ m, 0 ≤ W m := fun m => Finset.sum_nonneg fun _ _ => sq_nonneg _; have hW0 : W 0 = fh a ∅ ^ 2 := by
    dsimp [W]; rw [Finset.sum_eq_single ∅]
    · intro U hU hne; exact (hne (Finset.card_eq_zero.mp (Finset.mem_filter.mp hU).2.symm)).elim
    · intro hn; exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)).elim
  have hsum_W : ∑ m ∈ Finset.Iic n, W m = 1 := (by rw [← hparse1]; dsimp [W]; rw [← Finset.sum_fiberwise_of_maps_to (g := fun U : Finset (Fin n) => U.card) (t := Finset.Iic n) fun U _ => Finset.mem_Iic.mpr (by simpa using Finset.card_le_univ U)]; exact Finset.sum_congr rfl fun m _ => Finset.sum_congr (by ext U; simp [eq_comm]) fun _ _ => rfl); have hsum_mW : ∑ m ∈ Finset.Iic n, (m : ℝ) * W m = ∑ i : Fin n, infC a i := by
    rw [sum_infC_eq_card, ← Finset.sum_fiberwise_of_maps_to (g := fun U : Finset (Fin n) => U.card) (t := Finset.Iic n) fun U _ => Finset.mem_Iic.mpr (by simpa using Finset.card_le_univ U)]; refine Finset.sum_congr rfl fun m _ => ?_; dsimp [W]; rw [Finset.mul_sum]; refine Finset.sum_congr (by ext U; simp [eq_comm]) fun U hU => by rw [(Finset.mem_filter.mp hU).2]
  set V := 1 - W 0; set I := ∑ i : Fin n, infC a i; have hV_eq : ∑ m ∈ (Finset.Iic n).erase 0, W m = V := (by have := Finset.add_sum_erase (Finset.Iic n) W (Finset.mem_Iic.mpr (Nat.zero_le n)); dsimp [V]; linarith); have hV_nn : 0 ≤ V := (by rw [← hV_eq]; exact Finset.sum_nonneg fun m _ => hW_nn m); have hI_nn : 0 ≤ I := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hV_nn.eq_or_lt with hV0 | hVp
  · have hWpos0 : ∀ m ∈ (Finset.Iic n).erase 0, W m = 0 := fun m hm => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hW_nn _).mp (hV_eq.trans hV0.symm) m hm
    change ∑ m ∈ Finset.Iic n, negMulLog (W m) ≤ _; rw [← Finset.add_sum_erase (Finset.Iic n) (fun m => negMulLog (W m)) (Finset.mem_Iic.mpr (Nat.zero_le n)), Finset.sum_eq_zero fun m hm => (by rw [hWpos0 m hm, negMulLog_zero]), add_zero, show W 0 = 1 by dsimp [V] at hV0; linarith, negMulLog_one]; exact mul_nonneg (by linarith [log_pos one_lt_two]) hI_nn
  · have hI_ge_V : V ≤ I := by
      rw [← hV_eq, ← hsum_mW, ← Finset.add_sum_erase (Finset.Iic n) _ (Finset.mem_Iic.mpr (Nat.zero_le n)), Nat.cast_zero, zero_mul, zero_add]; refine Finset.sum_le_sum fun m hm => ?_; have hm1 : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hm).1); nlinarith [hW_nn m]
    have hI_pos : 0 < I := lt_of_lt_of_le hVp hI_ge_V; let q (m : ℕ) := W m / V; let μ := I / V; have hμ_ge1 : 1 ≤ μ := (one_le_div hVp).mpr hI_ge_V; have hsplit : ∑ m ∈ Finset.Iic n, negMulLog (W m) = h2 V + V * ∑ m ∈ (Finset.Iic n).erase 0, negMulLog (q m) := by
      rw [← Finset.add_sum_erase (Finset.Iic n) (fun m => negMulLog (W m)) (Finset.mem_Iic.mpr (Nat.zero_le n))]; have hterm : ∀ m ∈ (Finset.Iic n).erase 0, negMulLog (W m) = V * negMulLog (q m) - W m * log V := fun m _ => by rw [show W m = V * q m by dsimp [q]; field_simp [hVp.ne'], negMulLog_mul_pos hVp (div_nonneg (hW_nn m) hVp.le), show V * q m = W m by dsimp [q]; field_simp [hVp.ne']]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hV_eq]; unfold h2 negMulLog; rw [show 1 - V = W 0 by dsimp [V]; ring]; ring
    have hgeom : ∑ m ∈ (Finset.Iic n).erase 0, negMulLog (q m) ≤ μ := by
      let r (m : ℕ) := (1 / μ) * ((μ - 1) / μ) ^ (m - 1); have hsum_q : ∑ m ∈ (Finset.Iic n).erase 0, q m = 1 := (by dsimp [q]; rw [← Finset.sum_div, hV_eq, div_self hVp.ne']); have hsum_mq : ∑ m ∈ (Finset.Iic n).erase 0, (m : ℝ) * q m = μ := by
        dsimp [q, μ]; rw [show (∑ m ∈ (Finset.Iic n).erase 0, (m : ℝ) * (W m / V)) = (∑ m ∈ (Finset.Iic n).erase 0, (m : ℝ) * W m) / V by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring]; congr 1; have := Finset.add_sum_erase (Finset.Iic n) (fun m => (m : ℝ) * W m) (Finset.mem_Iic.mpr (Nat.zero_le n)); simp only [Nat.cast_zero, zero_mul, zero_add] at this; rw [← hsum_mW, ← this]
      rcases hμ_ge1.eq_or_lt with hμ1 | hμ_gt1
      · have hq_gt1 : ∀ m ∈ (Finset.Iic n).erase 0, 2 ≤ m → q m = 0 := fun m hm hm2 => by
          have h0 : ∑ k ∈ (Finset.Iic n).erase 0, ((k : ℝ) - 1) * q k = 0 := (by simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib, hsum_mq, hsum_q, ← hμ1, sub_self]); have hnn : ∀ k ∈ (Finset.Iic n).erase 0, 0 ≤ ((k : ℝ) - 1) * q k := fun k hk =>
            mul_nonneg (by have hk1 : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hk).1); linarith) (div_nonneg (hW_nn k) hVp.le)
          have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 m hm; exact (mul_eq_zero.mp hzero).resolve_left (by have hm2' : (2 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm2); linarith)
        have hq1_le : ∑ m ∈ (Finset.Iic n).erase 0, negMulLog (q m) = 0 := by
          by_cases h1mem : 1 ∈ (Finset.Iic n).erase 0
          · have hq1 : q 1 = 1 := by
              rw [← hsum_q, ← Finset.add_sum_erase _ _ h1mem]; rw [Finset.sum_eq_zero fun m hm => hq_gt1 m (Finset.mem_erase.mp hm).2 (by have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1; have hne1 := (Finset.mem_erase.mp hm).1; omega), add_zero]
            rw [← Finset.add_sum_erase _ _ h1mem, hq1, negMulLog_one, zero_add]; exact Finset.sum_eq_zero fun m hm => by rw [hq_gt1 m (Finset.mem_erase.mp hm).2 (by have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1; have hne1 := (Finset.mem_erase.mp hm).1; omega), negMulLog_zero]
          · exfalso; have : ∑ m ∈ (Finset.Iic n).erase 0, q m = 0 := Finset.sum_eq_zero fun m hm => hq_gt1 m hm (by have hne0 := (Finset.mem_erase.mp hm).1; have hne1 : m ≠ 1 := fun e => h1mem (e ▸ hm); omega); linarith
        linarith
      · have hsum_r_le1 : ∑ m ∈ (Finset.Iic n).erase 0, r m ≤ 1 := by
          set ρ := (μ - 1) / μ; have hρ0 : 0 < ρ := div_pos (by linarith) (by linarith); have h1mρ : 1 - ρ = 1 / μ := (by dsimp [ρ]; field_simp [(by linarith : μ ≠ 0)]; ring); have hgeom_sum : ∑ k ∈ Finset.range n, (1 - ρ) * ρ ^ k = 1 - ρ ^ n := by rw [← Finset.mul_sum, geom_sum_eq (show ρ ≠ 1 by linarith [h1mρ, show (0 : ℝ) < 1 / μ by positivity])]; field_simp [show ρ - 1 ≠ 0 by linarith [h1mρ, show (0 : ℝ) < 1 / μ by positivity]]; ring
          have hbij : ∑ m ∈ (Finset.Iic n).erase 0, r m = ∑ k ∈ Finset.range n, (1 - ρ) * ρ ^ k := Finset.sum_bij (fun m _ => m - 1) (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Iic.mp (Finset.mem_erase.mp hm).2; have := (Finset.mem_erase.mp hm).1; omega))
              (fun m1 h1 m2 h2 e => by have := (Finset.mem_erase.mp h1).1; have := (Finset.mem_erase.mp h2).1; omega)
              (fun k hk => ⟨k + 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Iic.mpr (by have := Finset.mem_range.mp hk; omega)⟩, by omega⟩)
              (fun m _ => by dsimp [r, ρ]; rw [h1mρ])
          rw [hbij, hgeom_sum]; linarith [pow_nonneg hρ0.le n]
        have hpt_kl : ∀ m ∈ (Finset.Iic n).erase 0, negMulLog (q m) + q m * log (r m) ≤ r m - q m := fun m _ => by
          have hrp : 0 < r m := by dsimp [r]; positivity
          rcases (div_nonneg (hW_nn m) hVp.le).eq_or_lt with hq0 | hqp
          · have hq0' : q m = 0 := hq0.symm; rw [hq0', negMulLog_zero, zero_mul, add_zero, sub_zero]; exact hrp.le
          · have hl := log_le_sub_one_of_pos (div_pos hrp hqp); rw [log_div hrp.ne' hqp.ne'] at hl; have hm := mul_le_mul_of_nonneg_left hl hqp.le; rw [mul_sub (W m / V) (r m / (W m / V)) 1, mul_div_cancel₀ _ hqp.ne', mul_one] at hm; unfold negMulLog; dsimp [q]; linarith
        have hkl := Finset.sum_le_sum hpt_kl; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_q] at hkl; have hlog_r : ∑ m ∈ (Finset.Iic n).erase 0, q m * log (r m) = -μ * log μ + (μ - 1) * log (μ - 1) := by
          have hterm : ∀ m ∈ (Finset.Iic n).erase 0, q m * log (r m) = -q m * log μ + ((m : ℝ) - 1) * q m * (log (μ - 1) - log μ) := fun m hm => (by dsimp [r]; rw [log_mul (by positivity) (by positivity), one_div, log_inv, log_pow, log_div (x := μ - 1) (y := μ) (by linarith) (by linarith), Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hm).1), Nat.cast_one]; ring); rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          have h1 : ∑ m ∈ (Finset.Iic n).erase 0, -q m * log μ = -log μ := by rw [show (∑ m ∈ (Finset.Iic n).erase 0, -q m * log μ) = -(∑ m ∈ (Finset.Iic n).erase 0, q m) * log μ by rw [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul], hsum_q]; ring
          have h2 : ∑ m ∈ (Finset.Iic n).erase 0, ((m : ℝ) - 1) * q m * (log (μ - 1) - log μ) = (μ - 1) * (log (μ - 1) - log μ) := (by rw [← Finset.sum_mul]; congr 1; simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib, hsum_mq, hsum_q]); rw [h1, h2]; ring
        have hent_geom_le : μ * log μ - (μ - 1) * log (μ - 1) ≤ μ := (by have hl := log_le_sub_one_of_pos (div_pos (by linarith : 0 < μ) (by linarith : 0 < μ - 1)); rw [log_div (by linarith) (by linarith)] at hl; have hm := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ μ - 1); rw [mul_sub (μ - 1) (μ / (μ - 1)) 1, mul_div_cancel₀ _ (by linarith : μ - 1 ≠ 0), mul_one] at hm; have hlogμ : log μ ≤ μ - 1 := log_le_sub_one_of_pos (by linarith); linarith); linarith
    have hharper := h2_var_le_two_log2_inf a hbool; have hV_h2 : h2 V = h2 (1 - fh a ∅ ^ 2) := (by dsimp [V]; rw [hW0]); rw [hsplit, hV_h2]; have hVμ : V * μ = I := mul_div_cancel₀ I hVp.ne'; have hm := mul_le_mul_of_nonneg_left hgeom hVp.le; rw [hVμ] at hm; linarith
private theorem thm4_ln_n_cancellation {n : ℕ} (φ : (Fin n → Bool) → ℝ) : let N (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) := ∑ i : Fin n, (u x - u (fl x i))
    avg (fun x => 8 * N φ x * φ x ^ 3 - 6 * N (fun y => φ y ^ 2) x * φ x ^ 2) = ∑ i : Fin n, avg (fun x => (φ x - φ (fl x i)) ^ 4) := by
  intro N; have h1 : (fun x => 8 * N φ x * φ x ^ 3 - 6 * N (fun y => φ y ^ 2) x * φ x ^ 2) = fun x => ∑ i : Fin n, (8 * (φ x - φ (fl x i)) * φ x ^ 3 - 6 * (φ x ^ 2 - φ (fl x i) ^ 2) * φ x ^ 2) := funext fun x => (by dsimp [N]; rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]); rw [h1, avg_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  have hfl := avg_flip i (fun x => 8 * (φ x - φ (fl x i)) * φ x ^ 3 - 6 * (φ x ^ 2 - φ (fl x i) ^ 2) * φ x ^ 2); have hsum : avg (fun x => 8 * (φ x - φ (fl x i)) * φ x ^ 3 - 6 * (φ x ^ 2 - φ (fl x i) ^ 2) * φ x ^ 2) + avg (fun x => 8 * (φ (fl x i) - φ (fl (fl x i) i)) * φ (fl x i) ^ 3 - 6 * (φ (fl x i) ^ 2 - φ (fl (fl x i) i) ^ 2) * φ (fl x i) ^ 2) = avg (fun x => 2 * (φ x - φ (fl x i)) ^ 4) := by rw [← avg_add]; refine congrArg avg (funext fun x => ?_); rw [fl_fl]; ring
  rw [hfl, avg_const_mul] at hsum; linarith
end OMA.FEIR40H1
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R40.H1 := by
  open OMA.FEIR40H1 OMA.S_wpc_entropy_influence_conjecture Real Function Finset in
  refine ⟨fun G _ _ => ?_, fun m w φ hw hw1 hφ => ?_, fun n => ⟨fun φ => ⟨?_, fun i j hij hφ => ?_⟩, fun a ha => ?_⟩⟩
  · have hQ_eq : ∀ u : G → ℂ, (∑ χ : AddChar G ℂ, negMulLog (‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, u x * star (χ x)‖ ^ 2)) = entG u := fun u => by
      unfold entG fG; rfl
    refine ⟨fun u hu hcond => ?_, fun h4 φ hφ => ?_⟩
    · dsimp only; rw [hQ_eq, hQ_eq]; rcases hcond with h2v | h4
      · exact thm1_two_valued_squaring G u hu h2v
      · exact (thm1_card4 G h4).1 u hu
    · dsimp only; have hfn : (fun s : ℝ => ∑ χ : AddChar G ℂ, negMulLog (‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, ((fun x : ℝ => (Complex.I * ↑x).exp) ∘ (s • φ)) x * star (χ x)‖ ^ 2)) = fun s => entG (expI ∘ (s • φ)) := funext fun s => hQ_eq _; rw [hfn, hQ_eq]; exact (thm1_card4 G h4).2 φ hφ
  · exact thm1_omega2_mixture m w φ hw hw1 hφ
  · exact thm4_ln_n_cancellation φ
  · exact thm1_two_bit_marginal φ i j hij hφ
  · obtain ⟨hM, h2D, hfl, hsub⟩ := thm2_op1_4a a ha; refine ⟨hM, h2D, hfl, hsub, fun hbool => ⟨thm4_degree_entropy a hbool, fun j => thm2_op1_4b a hbool j⟩, fun i j hij => thm3_two_parity a ha i j hij⟩
