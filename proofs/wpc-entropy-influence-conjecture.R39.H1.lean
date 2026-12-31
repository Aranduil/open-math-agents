-- Credit: @asystemoffields
import OMAReductions.R_wpc_entropy_influence_conjecture_R39
/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R39.H1`
We prove all four Phase-68 breakthroughs bundled in
`OMA.R_wpc_entropy_influence_conjecture_R39.H1` purely with finite sums and elementary
calculus (zero `MeasureTheory`, zero integrals, zero interval arithmetic):
1. **Theorem 1 (`OP1-3A` & `OP1-3B`)**: Even-parity subcube Gross-LSI with exact
   `± 2 ∑_j I_j^2` cancellation yielding `E_z ≤ B_ZU ≤ (1 - ‖p‖_2^2) log 2 + 2 V I ≤ (2 log 2) V(1 - V/2) + 2 V I`,
   exact global small-bias OP1 closure for `p_1 ≤ 1/10`, and monotone/unate constant `2 - 2 log 2` closure.
2. **Theorem 2 (`P68-2A`)**: Universal Tsallis-`k` (`k ≥ 2`) additive-energy identity on EVERY
   finite abelian group `G` via `AddChar G ℂ`, constant-zero `m`-power `T_k(v^m) ≤ m^2 T_k(v)`,
   Hilbertian triangle inequality, sub-parallelogram inequality, and semicircle phase-flow `T_2'(1) ≤ 2 T_2(1)`.
3. **Theorem 3 (`P68-2B`)**: Purely analytic universal `p_0'(1) ≤ 2 p_0(1)` on every finite
   abelian group `G`, and complete purely analytic proof of `H_{Ω_2}'(1) ≤ 2 H_{Ω_2}(1)` on all of `Ω_2`.
4. **Theorem 4 (`P68-2B(3)` + `P68-2A(3)` + `P68-1A`)**: Sharp `h_2(Var(f)) ≤ (2 log 2) I(f)`
   and variance-weighted Fourier-sparsity FEI, exact 2-variable parity influence identity,
   elementary inductive Maassen–Uffink entropic uncertainty on `Ω_n`, and exact block-residual
   non-negativity & bipartition identities.
-/
namespace OMA.FEIR39H1
open OMA.S_wpc_entropy_influence_conjecture Finset Real Function
open scoped symmDiff
/-! ### Part 0: Core Discrete Fourier, 1-Bit Inequalities, Harper, & Tensorization Toolkit -/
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
private noncomputable def dPair (x y : ℝ) : ℝ := negMulLog ((x + y) / 2) - (negMulLog x + negMulLog y) / 2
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
private lemma avg_symmDiff {n : ℕ} (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (x ∆ z)) = avg g := by
  have hinv : Function.Involutive (fun x : Fin n → Bool => x ∆ z) := fun x => by ext i; simp [Pi.symmDiff_apply]
  unfold avg; congr 1; exact Equiv.sum_comp hinv.toPerm g
private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) : avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) + avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg; rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]; simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring
private lemma sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (A : Finset ι) (a b : ι → ℝ) : ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) = b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
      have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) = a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]; congr 1; exact Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq; have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h); simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun T => T.erase j) heq
    · rw [Finset.disjoint_left]; intro S hS him; rcases Finset.mem_image.mp him with ⟨T, _, rfl⟩; exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
private lemma chi_flip {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) : chi S (fl x i) = if i ∈ S then -chi S x else chi S x := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]; unfold chi fl; rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
    have hrest : ∏ j ∈ S.erase i, sgn (update x i (!(x i)) j) = ∏ j ∈ S.erase i, sgn (x j) := Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; cases x i <;> simp [sgn]
  · rw [if_neg hi]; unfold chi fl; exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
private lemma chi_symmDiff {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) : chi S (x ∆ y) = chi S x * chi S y := by unfold chi; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by simp [sgn_xor]
private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) : chi S x * chi T x = chi (S ∆ T) x := by
  have h : ∀ A : Finset (Fin n), chi A x = ∏ i : Fin n, if i ∈ A then sgn (x i) else 1 := fun A => by unfold chi; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  rw [h S, h T, h (S ∆ T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]
  cases x i <;> norm_num [sgn]
private lemma sum_fset_chi {n : ℕ} (x y : Fin n → Bool) : ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]; exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [h]; rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by ext S; simp, sum_powerset_prod_ite]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]; simp [show ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 from fun i => by cases x i <;> norm_num [sgn]]
  · rw [if_neg hxy]; have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]
private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) : avg (fun x => chi S x) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [chi, avg_const]
  · rw [if_neg hS]; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS; have h1 := avg_flip i (fun x => chi S x)
    have h2 : avg (fun x => chi S (fl x i)) = -avg (fun x => chi S x) := (by rw [show (fun x => chi S (fl x i)) = fun x => -chi S x from funext fun x => by rw [chi_flip, if_pos hi], avg_neg_fn])
    linarith
private lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) : avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by simp_rw [chi_mul_chi, avg_chi]; by_cases h : S = T <;> simp [h]
private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := (by positivity)
  have h1 : ∑ S : Finset (Fin n), fh g S * chi S x = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
    simp only [fh, avg, mul_assoc]; rw [← Finset.mul_sum]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [h1]; simp_rw [sum_fset_chi]
  have hdiag : ∑ y : Fin n → Bool, g y * (if y = x then (2 : ℝ) ^ n else 0) = g x * (2 : ℝ) ^ n := by
    have : ∀ y : Fin n → Bool, g y * (if y = x then (2 : ℝ) ^ n else 0) = if y = x then g x * (2 : ℝ) ^ n else 0 := fun y => by by_cases hy : y = x <;> simp [hy]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hdiag, inv_pow]; field_simp
private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) : ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := (by positivity)
  calc ∑ S : Finset (Fin n), fh g S ^ 2
      = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ S : Finset (Fin n), ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, ∑ y, g x * g y * ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x ^ 2) := by
        unfold avg; have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h, inv_pow]; field_simp
private lemma di_update_self {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) (b : Bool) : di g i (update x i b) = di g i x := by simp [di]
private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ) (hv : ∀ x b, v (update x i b) = v x) : avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool, h x * (sgn (x i) * v x) + h (fl x i) * (sgn (fl x i i) * v (fl x i)) = 2 * (di h i x * v x) := fun x => by
    unfold fl di; rw [Function.update_self, hv x !(x i)]; cases hxi : x i
    · have hf : update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hf]; ring
    · have ht : update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, ht]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x)); have h2 : avg (fun x => h x * (sgn (x i) * v x)) + avg (fun x => h (fl x i) * (sgn (fl x i i) * v (fl x i))) = avg (fun x => 2 * (di h i x * v x)) := (by rw [← avg_add]; exact congrArg avg (funext hpair))
  rw [h1, avg_const_mul] at h2; linarith
private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) : fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x, di g i (fl x i) * chi S (fl x i) = -(di g i x * chi S x) := fun x => by rw [chi_flip, if_pos hi]; unfold fl; rw [di_update_self]; ring
    have h1 : fh (di g i) S = -fh (di g i) S := by
      calc fh (di g i) S = avg (fun x => di g i (fl x i) * chi S (fl x i)) := (avg_flip i _).symm
        _ = avg (fun x => -(di g i x * chi S x)) := congrArg avg (funext hneg)
        _ = -fh (di g i) S := avg_neg_fn _
    linarith
  · rw [if_neg hi]; unfold fh; rw [avg_di_mul_indep i g (chi S) fun x b => Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]]
    refine congrArg avg (funext fun x => ?_); unfold chi; rw [Finset.prod_insert hi]
private lemma sum_filter_insert {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) : ∑ S : Finset (Fin n) with i ∈ S, F S = ∑ T : Finset (Fin n) with i ∉ T, F (insert i T) := by
  refine Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by simp) ?_ ?_ ?_
  · intro S₁ h1 S₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simpa [Finset.insert_erase h1, Finset.insert_erase h2] using congrArg (insert i) heq
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT; exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; rw [Finset.insert_erase hS]
private lemma avg_di_sq_eq_infC {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : avg (fun x => di g i x ^ 2) = infC g i := by
  rw [← parseval]; simp_rw [fh_di]; have hsq : ∀ T : Finset (Fin n), (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 = if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hsq, ← Finset.sum_filter]; exact (sum_filter_insert i (fun S => fh g S ^ 2)).symm
private lemma dirE_eq_sum_infC {n : ℕ} (g : (Fin n → Bool) → ℝ) : dirE g = ∑ i : Fin n, infC g i := Finset.sum_congr rfl fun i _ => avg_di_sq_eq_infC g i
private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    dirE g = (dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
  intro g0 g1; unfold dirE; rw [Fin.sum_univ_succ]
  have h0 : avg (fun x => di g 0 x ^ 2) = avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
    rw [avg_cons]; have hl : ∀ y, di g 0 (Fin.cons false y) ^ 2 = ((g0 y - g1 y) / 2) ^ 2 := fun y => by unfold di; simp [g0, g1]
    have hr : ∀ y, di g 0 (Fin.cons true y) ^ 2 = ((g0 y - g1 y) / 2) ^ 2 := fun y => by unfold di; simp [g0, g1]
    simp_rw [hl, hr]; ring
  have htail : ∀ i : Fin m, avg (fun x => di g i.succ x ^ 2) = (avg (fun y => di g0 i y ^ 2) + avg (fun y => di g1 i y ^ 2)) / 2 := fun i => by
    rw [avg_cons]; have hl : ∀ y, di g i.succ (Fin.cons false y) = di g0 i y := fun y => by unfold di; simp [g0, Fin.cons_update]
    have hr : ∀ y, di g i.succ (Fin.cons true y) = di g1 i y := fun y => by unfold di; simp [g1, Fin.cons_update]
    simp_rw [hl, hr]
  simp_rw [htail]; rw [← Finset.sum_div, Finset.sum_add_distrib, h0]; ring
private lemma fh_fl {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) : fh (fun x => g (fl x i)) S = if i ∈ S then -fh g S else fh g S := by
  unfold fh; rw [← avg_flip i]; have hpt : ∀ x, g (fl (fl x i) i) * chi S (fl x i) = if i ∈ S then -(g x * chi S x) else g x * chi S x := fun x => by rw [fl_fl, chi_flip]; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hpt]; by_cases hi : i ∈ S
  · simp only [hi, ite_true]; exact avg_neg_fn _
  · simp [hi]
private lemma sum_infC_eq_card {n : ℕ} (g : (Fin n → Bool) → ℝ) : ∑ i : Fin n, infC g i = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
  unfold infC; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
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
private lemma negMulLog_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) : negMulLog (∑ i ∈ s, a i) ≤ ∑ i ∈ s, negMulLog (a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [negMulLog]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]; have h1 := negMulLog_add_le (ha j (Finset.mem_insert_self j s)) (Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)); linarith [ih fun i hi => ha i (Finset.mem_insert_of_mem hi)]
private lemma hasDerivAt_artanh {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) : HasDerivAt artanh (1 / (1 - s ^ 2)) s := by
  have hd1 : HasDerivAt (fun u => log (1 + u)) (1 / (1 + s)) s := (by have ha : HasDerivAt (fun u => 1 + u) 1 s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)); exact (ha.log h1p.ne').congr_deriv (by ring))
  have hd2 : HasDerivAt (fun u => log (1 - u)) (-(1 / (1 - s))) s := (by have ha : HasDerivAt (fun u => 1 - u) (-1) s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)); exact (ha.log h1m.ne').congr_deriv (by ring))
  exact ((hd1.fun_sub hd2).div_const 2).congr_deriv (by
    have h1s : 1 - s ^ 2 ≠ 0 := (by nlinarith)
    field_simp [h1p.ne', h1m.ne', h1s]; ring)
private lemma hasDerivAt_psi {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) : HasDerivAt psi (artanh s) s := by
  have hd1 : HasDerivAt (fun u => (1 + u) * log (1 + u)) (log (1 + s) + 1) s := (by have ha : HasDerivAt (fun u => 1 + u) 1 s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id' s)); exact (ha.fun_mul (ha.log h1p.ne')).congr_deriv (by field_simp [h1p.ne']))
  have hd2 : HasDerivAt (fun u => (1 - u) * log (1 - u)) (-(log (1 - s) + 1)) s := (by have ha : HasDerivAt (fun u => 1 - u) (-1) s := (by simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)); exact (ha.fun_mul (ha.log h1m.ne')).congr_deriv (by field_simp [h1m.ne']; ring))
  have hfn : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := funext fun u => by unfold psi negMulLog; ring
  rw [hfn]; exact ((hd1.fun_add hd2).div_const 2).congr_deriv (by unfold artanh; ring)
private lemma psi_le_one_sub_sqrt {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : psi s ≤ 1 - √(1 - s ^ 2) := by
  have haux : ∀ t ∈ Set.Ioo (0 : ℝ) 1, artanh t ≤ t / √(1 - t ^ 2) := fun t ht => by
    let F : ℝ → ℝ := fun u => u / √(1 - u ^ 2) - artanh u
    have hF0 : F 0 = 0 := (by simp [F, artanh])
    have hcont : ContinuousOn F (Set.Icc 0 t) := by
      refine ContinuousOn.sub ?_ ?_
      · exact continuousOn_id.div (continuous_sqrt.continuousOn.comp (continuousOn_const.sub (continuousOn_pow 2)) fun _ _ => Set.mem_univ _)
          fun u hu => (sqrt_pos.mpr (by nlinarith [hu.1, hu.2, ht.2])).ne'
      · exact ((continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun u hu => (by linarith [hu.1] : (0 : ℝ) < 1 + u).ne').sub (continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun u hu => (by linarith [hu.2, ht.2] : (0 : ℝ) < 1 - u).ne')).div_const 2
    have hderiv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt F ((1 / √(1 - u ^ 2) - 1) / (1 - u ^ 2)) u := fun u hu => by
      have hu1 : 0 < 1 - u ^ 2 := (by nlinarith [hu.1, hu.2, ht.2]); have hsq : 0 < √(1 - u ^ 2) := sqrt_pos.mpr hu1; have hd_in : HasDerivAt (fun x => 1 - x ^ 2) (-2 * u) u := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      have hd_sq : HasDerivAt (fun x => √(1 - x ^ 2)) (-u / √(1 - u ^ 2)) u := (hd_in.sqrt hu1.ne').congr_deriv (by field_simp [hsq.ne'])
      have hd_q : HasDerivAt (fun x => x / √(1 - x ^ 2)) (1 / ((1 - u ^ 2) * √(1 - u ^ 2))) u := by
        refine ((hasDerivAt_id' u).fun_div hd_sq hsq.ne').congr_deriv ?_
        have hsq2 : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := sq_sqrt hu1.le; field_simp [hsq.ne', hu1.ne']; nlinarith
      exact (hd_q.fun_sub (hasDerivAt_artanh (by linarith [hu.1]) (by linarith [hu.2, ht.2]))).congr_deriv (by field_simp [hsq.ne', hu1.ne'])
    have hmono : MonotoneOn F (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont
      (fun u hu => by rw [interior_Icc] at hu; exact (hderiv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]; have hu1 : 0 < 1 - u ^ 2 := (by nlinarith [hu.1, hu.2, ht.2]); have hle1 : √(1 - u ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [hu.1])
        exact div_nonneg (sub_nonneg.mpr ((one_le_div (sqrt_pos.mpr hu1)).mpr hle1)) hu1.le)
    have h0le := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le; rw [hF0] at h0le; dsimp [F] at h0le; linarith
  let G : ℝ → ℝ := fun u => (1 - √(1 - u ^ 2)) - psi u
  have hG0 : G 0 = 0 := (by simp [G, psi, negMulLog])
  have hcont : ContinuousOn G (Set.Icc 0 1) := by
    have hpsi_c : ContinuousOn psi (Set.Icc 0 1) := by
      have hfn : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := funext fun u => by unfold psi negMulLog; ring
      rw [hfn]; exact ((continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id) fun _ _ => Set.mem_univ _).add (continuous_mul_log.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun _ _ => Set.mem_univ _)).div_const 2
    exact (continuousOn_const.sub (continuous_sqrt.continuousOn.comp (continuousOn_const.sub (continuousOn_pow 2)) fun _ _ => Set.mem_univ _)).sub hpsi_c
  have hmono : MonotoneOn G (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (fun u hu => by
      rw [interior_Icc] at hu; have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hd_in : HasDerivAt (fun x => 1 - x ^ 2) (-2 * u) u := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      exact (((hasDerivAt_const u (1 : ℝ)).fun_sub (hd_in.sqrt hu1.ne')).fun_sub (hasDerivAt_psi (by linarith [hu.1]) (by linarith [hu.2]))).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu; have hu1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsq : 0 < √(1 - u ^ 2) := sqrt_pos.mpr hu1; have hd_in : HasDerivAt (fun x => 1 - x ^ 2) (-2 * u) u := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      have hd : HasDerivAt G (u / √(1 - u ^ 2) - artanh u) u := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hd_in.sqrt hu1.ne')).fun_sub (hasDerivAt_psi (by linarith [hu.1]) (by linarith [hu.2]))).congr_deriv (by field_simp [hsq.ne']; ring)
      rw [hd.deriv]; linarith [haux u hu])
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0; rw [hG0] at h; dsimp [G] at h; linarith
private lemma gphi_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : gphi q ≤ 2 * q := by
  have hqq : 0 ≤ q - q ^ 2 := (by nlinarith); have hs0 : 0 ≤ 2 * √(q - q ^ 2) := (by positivity)
  have hs1 : 2 * √(q - q ^ 2) ≤ 1 := (by have : 4 * (q - q ^ 2) ≤ 1 := (by nlinarith [sq_nonneg (2 * q - 1)]); have hsq : √(q - q ^ 2) ≤ 1 / 2 := (by rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact sqrt_le_sqrt (by linarith)); linarith)
  have h1 := psi_le_one_sub_sqrt hs0 hs1; have hrad : 1 - (2 * √(q - q ^ 2)) ^ 2 = (1 - 2 * q) ^ 2 := (by rw [mul_pow, sq_sqrt hqq]; ring); rw [hrad, sqrt_sq_eq_abs] at h1; unfold gphi
  rcases le_total q (1 / 2) with hle | hge
  · rw [abs_of_nonneg (by linarith)] at h1; linarith
  · rw [abs_of_nonpos (by linarith)] at h1; linarith
private lemma pair_ent_eq_gphi (a b : ℝ) : negMulLog (a ^ 2 + b ^ 2) - (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 = (a ^ 2 + b ^ 2) * gphi (b ^ 2 / (a ^ 2 + b ^ 2)) := by
  set r : ℝ := a ^ 2 + b ^ 2; by_cases hr0 : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := (by nlinarith [sq_nonneg a, sq_nonneg b]); simp [r, ha, hb, negMulLog]
  have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0); set s : ℝ := 2 * |a * b| / r; have hs0 : 0 ≤ s := (by positivity)
  have hs1 : s ≤ 1 := by
    dsimp [s]; rw [div_le_one hr_pos]; rcases le_or_gt 0 (a * b) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (a - b)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (a + b)]
  have hplus_minus : negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2) = negMulLog (r * (1 + s)) + negMulLog (r * (1 - s)) := by
    have hrs : r * s = 2 * |a * b| := mul_div_cancel₀ _ hr_pos.ne'
    rcases le_or_gt 0 (a * b) with h | h
    · rw [abs_of_nonneg h] at hrs; rw [show (a + b) ^ 2 = r * (1 + s) by dsimp [r] at hrs ⊢; nlinarith, show (a - b) ^ 2 = r * (1 - s) by dsimp [r] at hrs ⊢; nlinarith]
    · rw [abs_of_neg h] at hrs; rw [show (a + b) ^ 2 = r * (1 - s) by dsimp [r] at hrs ⊢; nlinarith, show (a - b) ^ 2 = r * (1 + s) by dsimp [r] at hrs ⊢; nlinarith, add_comm]
  have hlhs : negMulLog r - (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 = r * psi s := (by rw [hplus_minus, negMulLog_mul_pos hr_pos (by linarith), negMulLog_mul_pos hr_pos (by linarith)]; unfold psi negMulLog; ring)
  have hs_eq : 2 * √(b ^ 2 / r - (b ^ 2 / r) ^ 2) = s := (by have h1 : b ^ 2 / r - (b ^ 2 / r) ^ 2 = (|a * b| / r) ^ 2 := (by rw [div_pow, div_pow, sq_abs]; dsimp [r]; field_simp [hr_pos.ne']; ring); rw [h1, sqrt_sq (by positivity)]; dsimp [s]; ring)
  rw [hlhs]; unfold gphi; rw [hs_eq]
private lemma dPair_sq_le (u v : ℝ) : dPair (u ^ 2) (v ^ 2) ≤ 2 * ((u - v) / 2) ^ 2 := by
  let a := (u + v) / 2; let b := (u - v) / 2
  have hu : u = a + b := (by dsimp [a, b]; ring); have hv : v = a - b := (by dsimp [a, b]; ring); have hmid : (u ^ 2 + v ^ 2) / 2 = a ^ 2 + b ^ 2 := (by dsimp [a, b]; ring); unfold dPair; rw [hmid, hu, hv, pair_ent_eq_gphi]; set r := a ^ 2 + b ^ 2
  by_cases hr0 : r = 0
  · rw [hr0, zero_mul]; positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
    have hq0 : 0 ≤ b ^ 2 / r := div_nonneg (sq_nonneg _) hr_pos.le; have hq1 : b ^ 2 / r ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith [sq_nonneg a]); have hg := mul_le_mul_of_nonneg_left (gphi_le_two_mul hq0 hq1) hr_pos.le
    have hsimp : r * (2 * (b ^ 2 / r)) = 2 * b ^ 2 := (by field_simp [hr_pos.ne']); linarith
private lemma artanh_div_strictMono : StrictMonoOn (fun s => artanh s / s) (Set.Ioo 0 1) := by
  have hsub : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < s / (1 - s ^ 2) - artanh s := fun s hs => by
    let g : ℝ → ℝ := fun u => u / (1 - u ^ 2) - artanh u
    have hg0 : g 0 = 0 := (by simp [g, artanh])
    have hcont : ContinuousOn g (Set.Icc 0 s) := by
      refine ContinuousOn.sub (continuousOn_id.div (continuousOn_const.sub (continuousOn_pow 2)) fun u hu => by nlinarith [hu.1, hu.2, hs.2]) ?_
      exact ((continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun u hu => (by linarith [hu.1] : (0 : ℝ) < 1 + u).ne').sub (continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun u hu => (by linarith [hu.2, hs.2] : (0 : ℝ) < 1 - u).ne')).div_const 2
    have hderiv : ∀ u ∈ Set.Ioo 0 s, HasDerivAt g (2 * u ^ 2 / (1 - u ^ 2) ^ 2) u := fun u hu => by
      have hu1 : 0 < 1 - u ^ 2 := (by nlinarith [hu.1, hu.2, hs.2])
      have hd1 : HasDerivAt (fun x => x / (1 - x ^ 2)) ((1 + u ^ 2) / (1 - u ^ 2) ^ 2) u := by
        have hd_in : HasDerivAt (fun x => 1 - x ^ 2) (-2 * u) u := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by ring); exact ((hasDerivAt_id' u).fun_div hd_in hu1.ne').congr_deriv (by field_simp [hu1.ne']; ring)
      exact (hd1.fun_sub (hasDerivAt_artanh (by linarith [hu.1]) (by linarith [hu.2, hs.2]))).congr_deriv (by field_simp [hu1.ne']; ring)
    have hsm : StrictMonoOn g (Set.Icc 0 s) := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont
      (fun u hu => by
        rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]; have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u ^ 2 := (by nlinarith [hu.1, hu.2, hs.2])
        positivity)
    have h := hsm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1; rwa [hg0] at h
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun s hs => ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun s hs => hs.1.ne'
    exact ((continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun s hs => (by linarith [hs.1] : (0 : ℝ) < 1 + s).ne').sub (continuousOn_log.comp (continuousOn_const.sub continuousOn_id) fun s hs => (by linarith [hs.2] : (0 : ℝ) < 1 - s).ne')).div_const 2
  · rw [interior_Ioo] at hs
    have hd : HasDerivAt (fun u => artanh u / u) ((s / (1 - s ^ 2) - artanh s) / s ^ 2) s := ((hasDerivAt_artanh (by linarith [hs.1]) (by linarith [hs.2])).fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv
        (by field_simp [hs.1.ne', (show 1 - s ^ 2 ≠ 0 by nlinarith [hs.1, hs.2])])
    rw [hd.deriv]; exact div_pos (hsub s hs) (sq_pos_of_pos hs.1)
private lemma gphi_le_h2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : gphi q ≤ h2 q := by
  have hsymm : ∀ x : ℝ, gphi (1 - x) = gphi x ∧ h2 (1 - x) = h2 x := fun x => by
    constructor
    · unfold gphi; congr 3; ring
    · unfold h2; ring_nf
  suffices hhalf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), gphi x ≤ h2 x by
    rcases le_total q (1 / 2) with hle | hge
    · exact hhalf q ⟨hq0, hle⟩
    · rw [← (hsymm q).1, ← (hsymm q).2]; exact hhalf (1 - q) ⟨by linarith, by linarith⟩
  intro x hx; let F : ℝ → ℝ := fun u => h2 u - gphi u
  have hF0 : F 0 = 0 := (by simp [F, h2, gphi, psi, negMulLog])
  have hFhalf : F (1 / 2) = 0 := by
    dsimp [F, h2, gphi, psi, negMulLog]; have hrad : (1 / 2 : ℝ) - (1 / 2) ^ 2 = (1 / 2) ^ 2 := (by norm_num)
    rw [hrad, sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2), show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 1 + (1 : ℝ) = 2 by norm_num, sub_self, log_zero, one_div, log_inv]; ring
  have hcont : ContinuousOn F (Set.Icc 0 (1 / 2)) := by
    have hh2 : ContinuousOn h2 (Set.Icc 0 (1 / 2)) := by
      have : h2 = fun u => -(u * log u) - (1 - u) * log (1 - u) := funext fun u => by unfold h2 negMulLog; ring
      rw [this]; exact continuous_mul_log.neg.continuousOn.sub (continuous_mul_log.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun _ _ => Set.mem_univ _)
    have hg : ContinuousOn gphi (Set.Icc 0 (1 / 2)) := by
      have hpsi_c : Continuous psi := by
        have hfn : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := funext fun u => by unfold psi negMulLog; ring
        rw [hfn]; exact ((continuous_mul_log.comp (continuous_const.add continuous_id)).add (continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2
      exact (hpsi_c.comp (continuous_const.mul (continuous_sqrt.comp (continuous_id.sub (continuous_pow 2))))).continuousOn
    exact hh2.sub hg
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (2 * (1 - 2 * u) * (artanh (1 - 2 * u) / (1 - 2 * u) - artanh (2 * √(u - u ^ 2)) / (2 * √(u - u ^ 2)))) u := fun u hu => by
    have hu0 : 0 < u := hu.1; have hu1 : u < 1 := (by linarith [hu.2]); have huq : 0 < u - u ^ 2 := (by nlinarith); have hsq : 0 < √(u - u ^ 2) := sqrt_pos.mpr huq; have hx_pos : 0 < 1 - 2 * u := (by linarith [hu.2]); have hx_lt1 : 1 - 2 * u < 1 := (by linarith)
    have hy_pos : 0 < 2 * √(u - u ^ 2) := (by positivity)
    have hy_lt1 : 2 * √(u - u ^ 2) < 1 := (by have hlt : 4 * (u - u ^ 2) < 1 := (by nlinarith [sq_pos_of_pos hx_pos]); have : √(u - u ^ 2) < 1 / 2 := (by rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact sqrt_lt_sqrt huq.le (by linarith)); linarith)
    have hdh2 : HasDerivAt h2 (log (1 - u) - log u) u := by
      have hd1 : HasDerivAt (fun t => t * log t) (log u + 1) u := ((hasDerivAt_id' u).fun_mul (hasDerivAt_log hu0.ne')).congr_deriv (by field_simp [hu0.ne'])
      have hd2 : HasDerivAt (fun t => (1 - t) * log (1 - t)) (-(log (1 - u) + 1)) u := by
        have ha : HasDerivAt (fun t => 1 - t) (-1) u := (by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)); exact (ha.fun_mul (ha.log (by linarith : 1 - u ≠ 0))).congr_deriv (by field_simp [(by linarith : 1 - u ≠ 0)]; ring)
      have hfn : h2 = fun t => -(t * log t + (1 - t) * log (1 - t)) := funext fun t => by unfold h2 negMulLog; ring
      rw [hfn]; exact (hd1.fun_add hd2).neg.congr_deriv (by ring)
    have hdg : HasDerivAt gphi (((1 - 2 * u) / √(u - u ^ 2)) * artanh (2 * √(u - u ^ 2))) u := by
      have hd_in : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * u) u := ((hasDerivAt_id' u).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      have hd_s : HasDerivAt (fun t => 2 * √(t - t ^ 2)) ((1 - 2 * u) / √(u - u ^ 2)) u := ((hd_in.sqrt huq.ne').const_mul 2).congr_deriv (by field_simp [hsq.ne']); exact ((hasDerivAt_psi (by linarith) (by linarith)).comp u hd_s).congr_deriv (by ring)
    have hart : log (1 - u) - log u = 2 * artanh (1 - 2 * u) := (by unfold artanh; rw [show 1 + (1 - 2 * u) = 2 * (1 - u) by ring, show 1 - (1 - 2 * u) = 2 * u by ring, log_mul (by norm_num) (by linarith : 1 - u ≠ 0), log_mul (by norm_num) hu0.ne']; ring)
    exact (hdh2.fun_sub hdg).congr_deriv (by rw [hart]; field_simp [hx_pos.ne', hsq.ne'])
  set c : ℝ := (2 - √2) / 4; have hc0 : 0 < c := (by dsimp [c]; nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]); have hc1 : c < 1 / 2 := (by dsimp [c]; linarith [sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)])
  have hmono : MonotoneOn F (Set.Icc 0 c) := monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
    (hcont.mono (Set.Icc_subset_Icc_right hc1.le))
    (fun u hu => by rw [interior_Icc] at hu; exact (hderiv u ⟨hu.1, lt_trans hu.2 hc1⟩).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu; rw [(hderiv u ⟨hu.1, lt_trans hu.2 hc1⟩).deriv]; have huq : 0 < u - u ^ 2 := (by nlinarith [hu.1, hu.2, hc1]); have hx_pos : 0 < 1 - 2 * u := (by linarith [hu.2, hc1]); have hy_pos : 0 < 2 * √(u - u ^ 2) := (by positivity)
      have hy_lt_x : 2 * √(u - u ^ 2) < 1 - 2 * u := by
        have hsq : (2 * √(u - u ^ 2)) ^ 2 < (1 - 2 * u) ^ 2 := by
          rw [mul_pow, sq_sqrt huq.le]; have h1 : 8 * u ^ 2 - 8 * u + 1 = 8 * (u - c) * (u - (2 + √2) / 4) := (by dsimp [c]; have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num); nlinarith)
          have h2 : u < (2 + √2) / 4 := (by linarith [hu.2, hc1, sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]); nlinarith [hu.2]
        nlinarith [sq_nonneg ((1 - 2 * u) - 2 * √(u - u ^ 2))]
      have hlt := artanh_div_strictMono ⟨hy_pos, by linarith [hu.1]⟩ ⟨hx_pos, by linarith [hu.1]⟩ hy_lt_x
      exact mul_nonneg (by positivity) (by linarith))
  have hanti : AntitoneOn F (Set.Icc c (1 / 2)) := antitoneOn_of_deriv_nonpos (convex_Icc c (1 / 2))
    (hcont.mono (Set.Icc_subset_Icc_left hc0.le))
    (fun u hu => by rw [interior_Icc] at hu; exact (hderiv u ⟨lt_trans hc0 hu.1, hu.2⟩).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Icc] at hu; rw [(hderiv u ⟨lt_trans hc0 hu.1, hu.2⟩).deriv]; have huq : 0 < u - u ^ 2 := (by nlinarith [hu.1, hu.2, hc0]); have hx_pos : 0 < 1 - 2 * u := (by linarith [hu.2]); have hy_pos : 0 < 2 * √(u - u ^ 2) := (by positivity)
      have hx_lt_y : 1 - 2 * u < 2 * √(u - u ^ 2) := by
        have hsq : (1 - 2 * u) ^ 2 < (2 * √(u - u ^ 2)) ^ 2 := by
          rw [mul_pow, sq_sqrt huq.le]; have h1 : 8 * u ^ 2 - 8 * u + 1 = 8 * (u - c) * (u - (2 + √2) / 4) := (by dsimp [c]; have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num); nlinarith)
          have h2 : u < (2 + √2) / 4 := (by linarith [hu.2, sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]); nlinarith [hu.1]
        nlinarith [sq_nonneg (2 * √(u - u ^ 2) - (1 - 2 * u))]
      have hy_lt1 : 2 * √(u - u ^ 2) < 1 := (by have : √(u - u ^ 2) < 1 / 2 := (by rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact sqrt_lt_sqrt huq.le (by nlinarith [sq_pos_of_pos hx_pos])); linarith)
      have hlt := artanh_div_strictMono ⟨hx_pos, by linarith [hu.1, hc0]⟩ ⟨hy_pos, hy_lt1⟩ hx_lt_y
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  rcases le_total x c with hle | hge
  · have h := hmono ⟨le_rfl, hc0.le⟩ ⟨hx.1, hle⟩ hx.1; rw [hF0] at h; dsimp [F] at h; linarith
  · have h := hanti ⟨hge, hx.2⟩ ⟨hc1.le, le_rfl⟩ hx.2; rw [hFhalf] at h; dsimp [F] at h; linarith
private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) ≤ log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0; simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0); let h : ℝ → ℝ := fun x => 2 * x * log 2 - (a + x) * log (a + x) + a * log a + x * log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) - log 2 * (a - b) = h b := by
        dsimp [h]; have habpos : 0 < a + b := by linarith
        rw [log_div (by norm_num) habpos.ne', one_div, one_div, log_inv, log_inv]; ring
      linarith
    have hh0 : h 0 = 0 := (by simp [h]); have hha : h a = 0 := by dsimp [h]; rw [show a + a = 2 * a by ring, log_mul (by norm_num) hapos.ne']; ring
    have hcont : ContinuousOn h (Set.Icc 0 a) := (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).sub (continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _))).add continuousOn_const |>.add continuous_mul_log.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt h (log (4 * x / (a + x))) x := fun x hx => by
      have hxpos : 0 < x := hx.1; have haxpos : 0 < a + x := (by linarith); have hd1 : HasDerivAt (fun t => 2 * t * log 2) (2 * log 2) x := (((hasDerivAt_id' x).const_mul 2).mul_const (log 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t => (a + t) * log (a + t)) (log (a + x) + 1) x := (by have ha_add : HasDerivAt (fun t => a + t) 1 x := ((hasDerivAt_const x a).fun_add (hasDerivAt_id' x)).congr_deriv (by ring); exact (ha_add.fun_mul (ha_add.log haxpos.ne')).congr_deriv (by field_simp [haxpos.ne']))
      have hd3 : HasDerivAt (fun t => t * log t) (log x + 1) x := ((hasDerivAt_id' x).fun_mul (hasDerivAt_log hxpos.ne')).congr_deriv (by field_simp [hxpos.ne'])
      exact (((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * log a))).fun_add hd3).congr_deriv (by
        rw [log_div (by positivity) haxpos.ne', log_mul (by norm_num) hxpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring)
    have hanti : AntitoneOn h (Set.Icc 0 (a / 3)) := antitoneOn_of_deriv_nonpos (convex_Icc 0 (a / 3))
      (hcont.mono (Set.Icc_subset_Icc_right (by linarith)))
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt)
      fun x hx => by rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]; exact log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1])) ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.2]))
    have hmono : MonotoneOn h (Set.Icc (a / 3) a) := monotoneOn_of_deriv_nonneg (convex_Icc (a / 3) a)
      (hcont.mono (Set.Icc_subset_Icc_left (by linarith)))
      (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt)
      fun x hx => by rw [interior_Icc] at hx; rw [(hderiv x ⟨by linarith [hx.1], hx.2⟩).deriv]; exact log_nonneg ((one_le_div (by linarith [hx.1])).mpr (by linarith [hx.1]))
    rcases le_total b (a / 3) with hle | hge
    · rw [← hh0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨hb0, hle⟩ hb0
    · rw [← hha]; exact hmono ⟨hge, hba⟩ ⟨by linarith, le_rfl⟩ hba
private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 2 * negMulLog (avg fun x => if f x then (1 : ℝ) else 0) ≤ log 2 * dirE (fun x => sgn (f x)) := by
  intro n; induction n with
  | zero =>
    intro f
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := (by ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0)
    unfold avg dirE; rw [hfun]; simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [negMulLog]
  | succ n ih =>
    intro f; let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    set p0 := avg fun y => if f0 y then (1 : ℝ) else 0; set p1 := avg fun y => if f1 y then (1 : ℝ) else 0; have hp0_nn : 0 ≤ p0 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp1_nn : 0 ≤ p1 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp_eq : avg (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avg_cons _
    have hdiff_le : |p0 - p1| ≤ avg fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2 := by
      have hsub : p0 - p1 = avg fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0) := (by dsimp [p0, p1]; rw [← avg_sub]); rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity)
      cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * negMulLog ((p0 + p1) / 2) - (negMulLog p0 + negMulLog p1) ≤ log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, negMulLog x = x * log (1 / x) := fun x => by unfold negMulLog; rw [one_div, log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * log (1 / ((p0 + p1) / 2))) = (p0 + p1) * log (2 / (p0 + p1)) := (by rw [one_div_div]; ring); rw [hrew, hrew, hrew, hhalf]; rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; rw [hp_eq, dirE_cons (fun x => sgn (f x))]; linarith [mul_le_mul_of_nonneg_left hdiff_le hlog2, ih f0, ih f1]
private lemma harper_bias {n : ℕ} (f : (Fin n → Bool) → Bool) : 2 * negMulLog ((1 - |fh (sgn ∘ f) ∅|) / 2) ≤ log 2 * ∑ i : Fin n, infC (sgn ∘ f) i := by
  set q := avg fun x => if f x then (1 : ℝ) else 0
  have hfh0 : fh (sgn ∘ f) ∅ = 1 - 2 * q := by
    have h1 : ∀ x : Fin n → Bool, (sgn ∘ f) x * chi ∅ x = 1 - 2 * (if f x then (1 : ℝ) else 0) := fun x => by simp only [Function.comp_apply, chi, Finset.prod_empty, mul_one]; cases f x <;> norm_num [sgn]
    unfold fh; simp_rw [h1]; rw [avg_sub, avg_const, avg_const_mul]
  have hmin : (1 - |fh (sgn ∘ f) ∅|) / 2 = min q (1 - q) := by
    rw [hfh0]; rcases le_total q (1 / 2) with hle | hge
    · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  rw [hmin, ← dirE_eq_sum_infC]
  rcases le_total q (1 - q) with hle | hge
  · rw [min_eq_left hle]; exact harper_cube n f
  · rw [min_eq_right hge]
    have hnot_q : avg (fun x => if !f x then (1 : ℝ) else 0) = 1 - q := by
      have : ∀ x, (if !f x then (1 : ℝ) else 0) = 1 - (if f x then (1 : ℝ) else 0) := fun x => by cases f x <;> norm_num
      simp_rw [this]; rw [avg_sub, avg_const]
    have hnot_dirE : dirE (fun x => sgn (!f x)) = dirE (sgn ∘ f) := by unfold dirE; refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => ?_); unfold di; simp only [Function.comp_apply]; cases f (update x i false) <;> cases f (update x i true) <;> norm_num [sgn]
    rw [← hnot_q, ← hnot_dirE]; exact harper_cube n (fun x => !f x)
private lemma ent_pair_convex_unnorm {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    let A := ∑ y, w y * a y; let B := ∑ y, w y * b y
    negMulLog (A + B) - negMulLog A - negMulLog B ≤ ∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) := by
  intro A B
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y); have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y)
  by_cases hAB0 : A + B = 0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := (by linarith); rw [hA0, hB0]; simp only [add_zero, negMulLog_zero, sub_self]
    have hzero : ∀ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) = 0 := fun y => by
      have h1 : w y * a y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hw z) (ha z)).mp hA0 y (Finset.mem_univ y); have h2 : w y * b y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hw z) (hb z)).mp hB0 y (Finset.mem_univ y)
      rcases mul_eq_zero.mp h1 with hwy | hay
      · rw [hwy, zero_mul]
      · rcases mul_eq_zero.mp h2 with hwy | hby
        · rw [hwy, zero_mul]
        · rw [hay, hby]; simp [negMulLog]
    rw [Finset.sum_eq_zero fun y _ => hzero y]
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB0)
  have h1 : ∀ (c : ι → ℝ), (∀ y, 0 ≤ c y) → (∀ y, c y ≤ a y + b y) → ∀ y : ι, w y * c y * log ((∑ z, w z * c z) / (A + B)) ≤ w y * c y * log (c y / (a y + b y)) + w y * ((∑ z, w z * c z) / (A + B) * (a y + b y) - c y) := fun c hc hcle y => by
    set C : ℝ := ∑ z, w z * c z; have hC_nn : 0 ≤ C := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hc z)
    by_cases hwy : w y * c y = 0
    · rw [hwy, zero_mul, zero_mul, zero_add]; rcases mul_eq_zero.mp hwy with hw0 | hc0
      · rw [hw0, zero_mul]
      · rw [hc0, sub_zero]; exact mul_nonneg (hw y) (mul_nonneg (div_nonneg hC_nn hAB_pos.le) (add_nonneg (ha y) (hb y)))
    · have hw_pos : 0 < w y := lt_of_le_of_ne (hw y) fun h => hwy (by rw [← h, zero_mul])
      have hc_pos : 0 < c y := lt_of_le_of_ne (hc y) fun h => hwy (by rw [← h, mul_zero]); have hab_pos : 0 < a y + b y := lt_of_lt_of_le hc_pos (hcle y); have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hw_pos hc_pos)
        (Finset.single_le_sum (f := fun z => w z * c z) (fun z _ => mul_nonneg (hw z) (hc z)) (Finset.mem_univ y))
      have hlog := log_le_sub_one_of_pos (div_pos (div_pos hC_pos hAB_pos) (div_pos hc_pos hab_pos)); rw [log_div (div_pos hC_pos hAB_pos).ne' (div_pos hc_pos hab_pos).ne'] at hlog; have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hw_pos hc_pos).le
      have hsimp : w y * c y * ((C / (A + B)) / (c y / (a y + b y)) - 1) = w y * (C / (A + B) * (a y + b y) - c y) := (by field_simp [hc_pos.ne', hAB_pos.ne', hab_pos.ne']); linarith
  have hsum_a := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 a ha (fun z => by linarith [hb z]) y
  have hsum_b := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 b hb (fun z => by linarith [ha z]) y
  simp_rw [Finset.sum_add_distrib] at hsum_a hsum_b
  have hcancel : (∑ y, w y * (A / (A + B) * (a y + b y) - a y)) + (∑ y, w y * (B / (A + B) * (a y + b y) - b y)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun y _ => ?_
    have h1' : A / (A + B) + B / (A + B) = 1 := (by field_simp [hAB_pos.ne']); have h2' : w y * (A / (A + B) * (a y + b y) - a y) + w y * (B / (A + B) * (a y + b y) - b y) = w y * ((A / (A + B) + B / (A + B) - 1) * (a y + b y)) := (by ring); rw [h2', h1']; ring
  have hL_eq : (∑ y, w y * a y * log (A / (A + B))) + (∑ y, w y * b y * log (B / (A + B))) = negMulLog (A + B) - negMulLog A - negMulLog B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; change A * log (A / (A + B)) + B * log (B / (A + B)) = _; simp only [negMulLog]; by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := by linarith
      rw [hA0, zero_add, log_div hB0 hB0]; ring
    · by_cases hB0 : B = 0
      · rw [hB0, add_zero, log_div hA0 hA0]; ring
      · rw [log_div hA0 hAB_pos.ne', log_div hB0 hAB_pos.ne']; ring
  have hR_eq : (∑ y, w y * a y * log (a y / (a y + b y))) + (∑ y, w y * b y * log (b y / (a y + b y))) = ∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [negMulLog]; by_cases hab0 : a y + b y = 0
    · have ha0 : a y = 0 := by linarith [ha y, hb y]
      have hb0 : b y = 0 := (by linarith [ha y, hb y]); rw [ha0, hb0]; ring
    · have hab_pos : 0 < a y + b y := lt_of_le_of_ne (add_nonneg (ha y) (hb y)) (Ne.symm hab0); by_cases ha0 : a y = 0
      · by_cases hb0 : b y = 0
        · rw [ha0, hb0]; ring
        · rw [ha0, zero_add, log_div hb0 hb0]; ring
      · by_cases hb0 : b y = 0
        · rw [hb0, add_zero, log_div ha0 ha0]; ring
        · rw [log_div ha0 hab_pos.ne', log_div hb0 hab_pos.ne']; ring
  change (∑ y, w y * a y * log (A / (A + B))) ≤ (∑ x, w x * a x * log (a x / (a x + b x))) + (∑ x, w x * (A / (A + B) * (a x + b x) - a x)) at hsum_a
  change (∑ y, w y * b y * log (B / (A + B))) ≤ (∑ x, w x * b x * log (b x / (a x + b x))) + (∑ x, w x * (B / (A + B) * (a x + b x) - b x)) at hsum_b; linarith
private lemma ent_pair_convex {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    let A := ∑ y, w y * a y; let B := ∑ y, w y * b y
    dPair A B ≤ ∑ y, w y * dPair (a y) (b y) := by
  intro A B
  have hphi : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → dPair x y = (x + y) / 2 * log 2 + (negMulLog (x + y) - negMulLog x - negMulLog y) / 2 := fun x y hx hy => by
    by_cases hxy : x + y = 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := (by linarith); simp [dPair, hx0, hy0, negMulLog]
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy); simp only [dPair, negMulLog]; rw [log_div hxy_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y); have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y); have hbase := ent_pair_convex_unnorm w a b hw ha hb; rw [hphi A B hA_nn hB_nn]
  have hrhs : ∑ y, w y * dPair (a y) (b y) = (A + B) / 2 * log 2 + (∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y))) / 2 := by
    have h1' : ∑ y, w y * dPair (a y) (b y) = ∑ y, (w y * ((a y + b y) / 2 * log 2) + w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) / 2) := Finset.sum_congr rfl fun y _ => by rw [hphi (a y) (b y) (ha y) (hb y)]; ring
    rw [h1', Finset.sum_add_distrib, ← Finset.sum_div]; congr 1; dsimp [A, B]; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrhs]; linarith
private lemma ent_tensorize_powerset {n : ℕ} (A : Finset (Fin n)) : ∀ (F : Finset (Fin n) → ℝ), (∀ T ∈ A.powerset, 0 ≤ F T) →
      let μ (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G T
      negMulLog (μ F) - μ (fun T => negMulLog (F T)) ≤ ∑ j ∈ A, μ (fun T => dPair (F T) (F (T ∆ {j}))) := by
  induction A using Finset.induction with
  | empty => intro F _ μ; simp [μ]
  | @insert j A hj ih =>
    intro F hF μ
    have hdisj : Disjoint A.powerset (A.powerset.image (insert j)) := (by rw [Finset.disjoint_left]; intro S hS him; rcases Finset.mem_image.mp him with ⟨T, _, rfl⟩; exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T)))
    have hinj : Set.InjOn (insert j) (A.powerset : Set (Finset (Fin n))) := fun S₁ h1 S₂ h2 heq => by
      have h1' : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp h1 h); have h2' : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp h2 h); simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using congrArg (fun T => T.erase j) heq
    have hsplit : ∀ G : Finset (Fin n) → ℝ, μ G = (((2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G T) + ((2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G (insert j T))) / 2 := fun G => by dsimp [μ]; rw [Finset.card_insert_of_notMem hj, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, pow_succ]; ring
    let μA (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ A.card * ∑ T ∈ A.powerset, G T
    let F0 : Finset (Fin n) → ℝ := fun T => F T
    let F1 : Finset (Fin n) → ℝ := fun T => F (insert j T)
    have hF0 : ∀ T ∈ A.powerset, 0 ≤ F0 T := fun T hT => hF T (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hT).trans (Finset.subset_insert j A)))
    have hF1 : ∀ T ∈ A.powerset, 0 ≤ F1 T := fun T hT => hF (insert j T) (Finset.mem_powerset.mpr (Finset.insert_subset_insert j (Finset.mem_powerset.mp hT))); have hpair := ent_pair_convex (ι := {T : Finset (Fin n) // T ∈ A.powerset})
      (fun _ => (2 : ℝ)⁻¹ ^ A.card) (fun T => F0 T.1) (fun T => F1 T.1) (fun _ => by positivity) (fun T => hF0 T.1 T.2) (fun T => hF1 T.1 T.2)
    have hsum_sub : ∀ G : Finset (Fin n) → ℝ, (∑ T : {T : Finset (Fin n) // T ∈ A.powerset}, (2 : ℝ)⁻¹ ^ A.card * G T.1) = μA G := fun G => by rw [← Finset.mul_sum, Finset.sum_coe_sort A.powerset G]
    dsimp only at hpair; rw [hsum_sub F0, hsum_sub F1, hsum_sub (fun T => dPair (F0 T) (F1 T))] at hpair
    have hhead : μ (fun T => dPair (F T) (F (T ∆ {j}))) = μA (fun T => dPair (F0 T) (F1 T)) := by
      rw [hsplit]
      have h1 : ∀ T ∈ A.powerset, T ∆ {j} = insert j T := fun T hT => by
        have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.mp hT h)
        ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT]
      have h2 : ∀ T ∈ A.powerset, (insert j T) ∆ {j} = T := fun T hT => by
        have hjT : j ∉ T := fun h => hj (Finset.mem_powerset.mp hT h)
        ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT]
      have ha : ∑ T ∈ A.powerset, dPair (F T) (F (T ∆ {j})) = ∑ T ∈ A.powerset, dPair (F0 T) (F1 T) := Finset.sum_congr rfl fun T hT => by rw [h1 T hT]
      have hb : ∑ T ∈ A.powerset, dPair (F (insert j T)) (F ((insert j T) ∆ {j})) = ∑ T ∈ A.powerset, dPair (F0 T) (F1 T) := Finset.sum_congr rfl fun T hT => by rw [h2 T hT]; unfold dPair; dsimp [F0, F1]; rw [add_comm (F (insert j T)), add_comm (negMulLog (F (insert j T)))]
      rw [ha, hb]; dsimp [μA]; ring
    have htail : ∀ i ∈ A, μ (fun T => dPair (F T) (F (T ∆ {i}))) = (μA (fun T => dPair (F0 T) (F0 (T ∆ {i}))) + μA (fun T => dPair (F1 T) (F1 (T ∆ {i})))) / 2 := fun i hi => by
      rw [hsplit]; congr 1; congr 1; dsimp [μA, F1]; congr 1; refine Finset.sum_congr rfl fun T _ => ?_
      have hij : j ≠ i := fun h => hj (h ▸ hi); have hcomm : (insert j T) ∆ {i} = insert j (T ∆ {i}) := by ext x; by_cases hxj : x = j <;> by_cases hxi : x = i <;> simp [Finset.mem_symmDiff, hxj, hxi, hij, hij.symm]
      rw [hcomm]
    rw [Finset.sum_insert hj, hhead, Finset.sum_congr rfl htail, ← Finset.sum_div, Finset.sum_add_distrib, hsplit F, hsplit (fun T => negMulLog (F T))]; have h0 := ih F0 hF0; have h1 := ih F1 hF1; dsimp [μA, F0, F1, dPair] at hpair h0 h1 ⊢; linarith
/-! ### Part 1: Theorem 1 (`OP1-3A` & `OP1-3B` — Even-Parity Subcube Magic-Cancellation OP1 Closure) -/
private lemma cond_ent_drop {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : α × β × γ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) :
    let pYZ (yz : β × γ) := ∑ x : α, p (x, yz); let pXY (xy : α × β) := ∑ z : γ, p (xy.1, xy.2, z); let pY (y : β) := ∑ x : α, ∑ z : γ, p (x, y, z)
    (∑ t, negMulLog (p t)) - (∑ yz, negMulLog (pYZ yz)) ≤ (∑ xy, negMulLog (pXY xy)) - (∑ y, negMulLog (pY y)) := by
  intro pYZ pXY pY
  have hpYZ_nn : ∀ yz, 0 ≤ pYZ yz := fun yz => Finset.sum_nonneg fun x _ => hp0 _; have hpXY_nn : ∀ xy, 0 ≤ pXY xy := fun xy => Finset.sum_nonneg fun z _ => hp0 _; have hpY_nn : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hp0 _
  let q : α × β × γ → ℝ := fun ⟨x, y, z⟩ => pXY (x, y) * pYZ (y, z) / pY y
  have hq_nn : ∀ t, 0 ≤ q t := fun ⟨x, y, z⟩ => div_nonneg (mul_nonneg (hpXY_nn _) (hpYZ_nn _)) (hpY_nn _)
  have hq_sum : ∑ t : α × β × γ, q t = 1 := by
    rw [Fintype.sum_prod_type]; have h1 : ∑ x : α, ∑ yz : β × γ, q (x, yz) = ∑ y : β, ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y := (by simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_comm); rw [h1]
    have hinner : ∀ y : β, ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y = pY y := fun y => by
      by_cases hy0 : pY y = 0
      · rw [hy0]; exact Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun x _ => by simp
      · have hxy : ∑ x : α, pXY (x, y) = pY y := rfl; have hyz : ∑ z : γ, pYZ (y, z) = pY y := by dsimp [pYZ, pY]; rw [Finset.sum_comm]
        calc ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y
            = (∑ z : γ, pYZ (y, z)) * (∑ x : α, pXY (x, y)) / pY y := by
              rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
          _ = pY y * pY y / pY y := by rw [hyz, hxy]
          _ = pY y := by field_simp [hy0]
    simp_rw [hinner]; rw [← hp1, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; dsimp [pY]; rw [Finset.sum_comm]
  have hpt : ∀ t : α × β × γ, negMulLog (p t) + p t * log (pYZ t.2) + p t * log (pXY (t.1, t.2.1)) - p t * log (pY t.2.1) ≤ q t - p t := by
    rintro ⟨x, y, z⟩; rcases (hp0 (x, y, z)).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; exact hq_nn (x, y, z)
    · have hYZpos : 0 < pYZ (y, z) := lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hp0 (x', y, z)) (Finset.mem_univ x))
      have hXYpos : 0 < pXY (x, y) := lt_of_lt_of_le hpos (Finset.single_le_sum (fun z' _ => hp0 (x, y, z')) (Finset.mem_univ z)); have hYpos : 0 < pY y := lt_of_lt_of_le hXYpos (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun z' _ => hp0 (x', y, z')) (Finset.mem_univ x))
      have hqpos : 0 < q (x, y, z) := div_pos (mul_pos hXYpos hYZpos) hYpos; have hm := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hqpos hpos)) hpos.le
      have hlog_eq : log (q (x, y, z) / p (x, y, z)) = log (pXY (x, y)) + log (pYZ (y, z)) - log (pY y) - log (p (x, y, z)) := (by dsimp [q]; rw [log_div hqpos.ne' hpos.ne', log_div (mul_pos hXYpos hYZpos).ne' hYpos.ne', log_mul hXYpos.ne' hYZpos.ne'])
      rw [hlog_eq] at hm; have hrhs : p (x, y, z) * (q (x, y, z) / p (x, y, z) - 1) = q (x, y, z) - p (x, y, z) := by field_simp [hpos.ne']
      unfold negMulLog; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, hp1, sub_self] at hsum
  have hA : ∑ t : α × β × γ, p t * log (pYZ t.2) = -(∑ yz : β × γ, negMulLog (pYZ yz)) := (by rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [negMulLog, ← Finset.sum_neg_distrib, ← Finset.sum_mul]; exact Finset.sum_congr rfl fun yz _ => by dsimp [pYZ]; ring)
  have hB : ∑ t : α × β × γ, p t * log (pXY (t.1, t.2.1)) = -(∑ xy : α × β, negMulLog (pXY xy)) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp only [negMulLog, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; dsimp [pXY]; ring
  have hC : ∑ t : α × β × γ, p t * log (pY t.2.1) = -(∑ y : β, negMulLog (pY y)) := (by rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]; simp only [negMulLog, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ => by simp_rw [← Finset.sum_mul]; dsimp [pY]; ring)
  rw [hA, hB, hC] at hsum; linarith
private lemma han_ineq_finset : ∀ (n : ℕ) (p : Finset (Fin n) → ℝ), (∀ S, 0 ≤ p S) → ∑ S, p S = 1 → ∑ i : Fin n, ((∑ S, negMulLog (p S)) - ∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (p S + p (insert i S))) ≤ ∑ S, negMulLog (p S) := by
  intro n; induction n with
  | zero =>
    intro p _ hp1
    have hfun : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := (by ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty S); rw [hfun] at hp1 ⊢; simp at hp1 ⊢; rw [hp1]; simp
  | succ n ih =>
    intro p hp0 hp1
    let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
      { toFun := fun ⟨b, T⟩ => if b then insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩) else T.map ⟨Fin.succ, Fin.succ_injective n⟩
        invFun := fun S => (0 ∈ S, S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h))
        left_inv := fun ⟨b, T⟩ => by ext <;> cases b <;> simp [Finset.mem_preimage]
        right_inv := fun S => by
          ext k; refine Fin.cases ?_ ?_ k
          · by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
          · intro j; by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0] <;> exact Finset.mem_preimage }
    let q : Finset (Fin n) → ℝ := fun T => p (e (false, T)) + p (e (true, T))
    have hq0 : ∀ T, 0 ≤ q T := fun T => add_nonneg (hp0 _) (hp0 _); have hq1 : ∑ T : Finset (Fin n), q T = 1 := (by rw [← hp1, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]; exact Finset.sum_congr rfl fun T _ => by rw [Fintype.sum_bool]; dsimp [q]; ring)
    have hdrop0 : (∑ S : Finset (Fin (n + 1)), if (0 : Fin (n + 1)) ∈ S then 0 else negMulLog (p S + p (insert 0 S))) = ∑ T : Finset (Fin n), negMulLog (q T) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]; have htr : ∑ T : Finset (Fin n), (if (0 : Fin (n + 1)) ∈ e (true, T) then 0 else negMulLog (p (e (true, T)) + p (insert 0 (e (true, T))))) = 0 := Finset.sum_eq_zero fun T _ => by simp [e]
      have hfa : ∑ T : Finset (Fin n), (if (0 : Fin (n + 1)) ∈ e (false, T) then 0 else negMulLog (p (e (false, T)) + p (insert 0 (e (false, T))))) = ∑ T : Finset (Fin n), negMulLog (q T) := Finset.sum_congr rfl fun T _ => by rw [if_neg (by simp [e])]; rfl
      rw [htr, hfa, zero_add]
    have hdrop_succ : ∀ j : Fin n, (∑ S : Finset (Fin (n + 1)), negMulLog (p S)) - (∑ S : Finset (Fin (n + 1)), if j.succ ∈ S then 0 else negMulLog (p S + p (insert j.succ S))) ≤ (∑ T : Finset (Fin n), negMulLog (q T)) - (∑ T : Finset (Fin n), if j ∈ T then 0 else negMulLog (q T + q (insert j T))) := fun j => by
      let Snot := {T : Finset (Fin n) // j ∉ T}
      let ej : (Bool × Snot) ≃ Finset (Fin n) :=
        { toFun := fun ⟨b, T⟩ => if b then insert j T.1 else T.1
          invFun := fun T => (j ∈ T, ⟨T.erase j, Finset.notMem_erase j T⟩)
          left_inv := fun ⟨b, ⟨T, hT⟩⟩ => by ext <;> cases b <;> simp [hT, Finset.erase_insert hT]
          right_inv := fun T => by by_cases hj : j ∈ T <;> simp [hj] }
      let P : Bool × Snot × Bool → ℝ := fun ⟨b0, T, bj⟩ => p (e (b0, ej (bj, T)))
      have hP1 : ∑ t : Bool × Snot × Bool, P t = 1 := by
        rw [← hp1, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b0 _ => ?_; rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      have hcd := cond_ent_drop (α := Bool) (β := Snot) (γ := Bool) (fun t => P (t.2.2, t.2.1, t.1)) (fun _ => hp0 _) (by
        rw [← hP1, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]; have h1 : ∀ T : Snot, ∑ bj : Bool, ∑ b0 : Bool, P (b0, T, bj) = ∑ b0 : Bool, ∑ bj : Bool, P (b0, T, bj) := fun _ => Finset.sum_comm
        simp_rw [h1]; exact Finset.sum_comm)
      have hHp : ∑ t : Bool × Snot × Bool, negMulLog (P (t.2.2, t.2.1, t.1)) = ∑ S, negMulLog (p S) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
        have h1 : ∀ T : Snot, ∑ bj : Bool, ∑ b0 : Bool, negMulLog (P (b0, T, bj)) = ∑ b0 : Bool, ∑ bj : Bool, negMulLog (P (b0, T, bj)) := fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b0 _ => by rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Finset.sum_comm]
      have hHp_drop : ∑ yz : Snot × Bool, negMulLog (∑ bj : Bool, P (yz.2, yz.1, bj)) = ∑ S, if j.succ ∈ S then 0 else negMulLog (p S + p (insert j.succ S)) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b0 _ => ?_; rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_bool]
        have htr : ∑ T : Snot, (if j.succ ∈ e (b0, ej (true, T)) then 0 else negMulLog (p (e (b0, ej (true, T))) + p (insert j.succ (e (b0, ej (true, T)))))) = 0 := Finset.sum_eq_zero fun T _ => by rw [if_pos (by cases b0 <;> simp [e, ej])]
        rw [htr, zero_add]; refine Finset.sum_congr rfl fun T _ => ?_
        rw [if_neg (by cases b0 <;> simp [e, ej, T.2]), Fintype.sum_bool]; dsimp [P]
        have hins : insert j.succ (e (b0, ej (false, T))) = e (b0, ej (true, T)) := by cases b0 <;> ext k <;> refine Fin.cases ?_ ?_ k <;> simp [e, ej]
        rw [hins, add_comm]
      have hHq : ∑ xy : Bool × Snot, negMulLog (∑ b0 : Bool, P (b0, xy.2, xy.1)) = ∑ T, negMulLog (q T) := (by rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun bj _ => Finset.sum_congr rfl fun T _ => by rw [Fintype.sum_bool]; dsimp [P, q]; rw [add_comm])
      have hHq_drop : ∑ T : Snot, negMulLog (∑ bj : Bool, ∑ b0 : Bool, P (b0, T, bj)) = ∑ T, if j ∈ T then 0 else negMulLog (q T + q (insert j T)) := by
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_bool]; have htr : ∑ T : Snot, (if j ∈ ej (true, T) then 0 else negMulLog (q (ej (true, T)) + q (insert j (ej (true, T))))) = 0 := Finset.sum_eq_zero fun T _ => by simp [ej]
        rw [htr, zero_add]; refine Finset.sum_congr rfl fun T _ => ?_
        rw [Fintype.sum_bool]; simp_rw [Fintype.sum_bool]; dsimp [P, q, ej]; rw [if_neg T.2]; congr 1; ring
      dsimp only at hcd; rw [hHp, hHp_drop, hHq, hHq_drop] at hcd; exact hcd
    rw [Fin.sum_univ_succ, hdrop0]; linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdrop_succ j, ih q hq0 hq1]
private lemma han_ineq_unnorm {n : ℕ} (p : Finset (Fin n) → ℝ) (hp0 : ∀ S, 0 ≤ p S) :
    let M := ∑ S, p S
    ∑ i : Fin n, ((∑ S, negMulLog (p S)) - ∑ S with i ∉ S, negMulLog (p S + p (insert i S))) ≤ (∑ S, negMulLog (p S)) - negMulLog M := by
  intro M; have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => hp0 _
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hp_zero : ∀ S, p S = 0 := fun S => (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hp0 T).mp hM0.symm S (Finset.mem_univ S)
    simp [hp_zero, ← hM0, negMulLog]
  · let q : Finset (Fin n) → ℝ := fun S => p S / M
    have hq0 : ∀ S, 0 ≤ q S := fun S => div_nonneg (hp0 S) hM_pos.le; have hq1 : ∑ S, q S = 1 := (by dsimp [q]; rw [← Finset.sum_div]; exact div_self hM_pos.ne'); have hmul := mul_le_mul_of_nonneg_left (han_ineq_finset n q hq0 hq1) hM_pos.le
    have hscale : ∀ S, negMulLog (p S) = M * negMulLog (q S) - p S * log M := fun S => by
      have hp_eq : p S = M * q S := (by dsimp [q]; field_simp [hM_pos.ne'])
      conv_lhs => rw [hp_eq]
      rw [negMulLog_mul_pos hM_pos (hq0 S), ← hp_eq]
    have hsum_L : ∑ S, negMulLog (p S) = M * ∑ S, negMulLog (q S) - M * log M := (by simp_rw [hscale, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rfl)
    have hpair_L : ∀ i : Fin n, ∑ S with i ∉ S, negMulLog (p S + p (insert i S)) = M * (∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (q S + q (insert i S))) - M * log M := fun i => by
      have hterm : ∀ S : Finset (Fin n), negMulLog (p S + p (insert i S)) = M * negMulLog (q S + q (insert i S)) - (p S + p (insert i S)) * log M := fun S => by
        have heq : p S + p (insert i S) = M * (q S + q (insert i S)) := (by dsimp [q]; field_simp [hM_pos.ne'])
        conv_lhs => rw [heq]
        rw [negMulLog_mul_pos hM_pos (add_nonneg (hq0 S) (hq0 _)), ← heq]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hfilt_eq : ∑ S with i ∉ S, negMulLog (q S + q (insert i S)) = ∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (q S + q (insert i S)) := by rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
      have hsum_M : ∑ S with i ∉ S, (p S + p (insert i S)) = M := (by rw [Finset.sum_add_distrib, ← sum_filter_insert i p]; have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S) p; simp only [not_not] at hsp; exact hsp)
      rw [hfilt_eq, hsum_M]
    rw [Finset.mul_sum] at hmul
    have hlhs : ∑ i : Fin n, ((∑ S, negMulLog (p S)) - ∑ S with i ∉ S, negMulLog (p S + p (insert i S))) = ∑ i : Fin n, M * ((∑ S, negMulLog (q S)) - ∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (q S + q (insert i S))) := Finset.sum_congr rfl fun i _ => by rw [hsum_L, hpair_L i]; ring
    rw [hlhs]; unfold negMulLog at *; linarith
private lemma fh_shift_expand {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) (z : Fin n → Bool) : fh (fun x => a x * a (x ∆ z)) U = ∑ R : Finset (Fin n), fh a (R ∆ U) * fh a R * chi R z := by
  have hexp : ∀ x, a x * a (x ∆ z) * chi U x = ∑ T : Finset (Fin n), ∑ R : Finset (Fin n), fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x) := fun x => by
    conv_lhs => rw [fourier_inversion a x, fourier_inversion a (x ∆ z)]
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun R _ => ?_
    rw [chi_symmDiff R x z, ← chi_mul_chi T U x]; ring
  change avg (fun x => a x * a (x ∆ z) * chi U x) = _; simp_rw [hexp, avg_sum]
  have hinner : ∀ T : Finset (Fin n), ∑ R : Finset (Fin n), avg (fun x => fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x)) = fh a T * fh a (T ∆ U) * chi (T ∆ U) z := fun T => by
    have hR : ∀ R : Finset (Fin n), avg (fun x => fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x)) = if R = T ∆ U then fh a T * fh a (T ∆ U) * chi (T ∆ U) z else 0 := fun R => by
      rw [avg_const_mul, avg_chi_mul_chi]; by_cases h : R = T ∆ U
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]; ring
    simp_rw [hR, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]; exact Finset.sum_bij (fun T _ => T ∆ U) (fun _ _ => Finset.mem_univ _)
    (fun T1 _ T2 _ h => by have := congrArg (· ∆ U) h; simpa using this)
    (fun R _ => ⟨R ∆ U, Finset.mem_univ _, by simp⟩) (fun T _ => by rw [symmDiff_symmDiff_cancel_right])
private lemma fh_hU_coeff {n : ℕ} (a : (Fin n → Bool) → ℝ) (U R : Finset (Fin n)) : fh (fun z => fh (fun x => a x * a (x ∆ z)) U) R = fh a (R ∆ U) * fh a R := by
  change avg (fun z => fh (fun x => a x * a (x ∆ z)) U * chi R z) = _; simp_rw [fh_shift_expand, Finset.sum_mul]; rw [avg_sum]
  have hQ : ∀ Q : Finset (Fin n), avg (fun z => fh a (Q ∆ U) * fh a Q * chi Q z * chi R z) = if Q = R then fh a (R ∆ U) * fh a R else 0 := fun Q => by
    have hmul : (fun z => fh a (Q ∆ U) * fh a Q * chi Q z * chi R z) = fun z => (fh a (Q ∆ U) * fh a Q) * (chi Q z * chi R z) := funext fun z => by ring
    rw [hmul, avg_const_mul, avg_chi_mul_chi]; split_ifs with h <;> simp [h]
  simp_rw [hQ, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private lemma hU_hyperplane {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) (z : Fin n → Bool) : fh (fun x => a x * a (x ∆ z)) U = chi U z * fh (fun x => a x * a (x ∆ z)) U := by
  unfold fh; conv_lhs => rw [← avg_symmDiff z]
  rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_); have hinv : (x ∆ z) ∆ z = x := (by ext i; simp [Pi.symmDiff_apply]); dsimp only; rw [hinv, chi_symmDiff U x z]; ring
private def fsetToBool {n : ℕ} : Finset (Fin n) ≃ (Fin n → Bool) :=
  { toFun := fun Z i => decide (i ∈ Z)
    invFun := fun z => Finset.univ.filter fun i => z i = true
    left_inv := fun Z => by ext i; simp
    right_inv := fun z => by ext i; cases hzi : z i <;> simp [hzi] }
private lemma fsetToBool_insert {n : ℕ} (j : Fin n) (Z : Finset (Fin n)) (hj : j ∉ Z) : fsetToBool (insert j Z) = fl (fsetToBool Z) j := by ext i; by_cases hij : i = j <;> simp [fsetToBool, fl, hij, hj]
private lemma chi_fsetToBool_eq {n : ℕ} (U Z : Finset (Fin n)) : chi U (fsetToBool Z) = (-1 : ℝ) ^ (U ∩ Z).card := by
  unfold chi; have h : ∀ i ∈ U, sgn (fsetToBool Z i) = if i ∈ Z then (-1 : ℝ) else 1 := fun i _ => by simp [fsetToBool, sgn]
  rw [Finset.prod_congr rfl h, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; congr 1
private lemma part_bij_U {n : ℕ} (U : Finset (Fin n)) (F : Finset (Fin n) → ℝ) : ∑ Z : Finset (Fin n), F Z = ∑ W ∈ Uᶜ.powerset, ∑ T ∈ U.powerset, F (W ∪ T) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun Z _ => (Z \ U, Z ∩ U)) ?_ ?_ ?_ ?_
  · intro Z _; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]; exact ⟨fun i hi => by simp [(Finset.mem_sdiff.mp hi).2], Finset.inter_subset_right⟩
  · intro Z1 _ Z2 _ heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2; rw [← Finset.sdiff_union_inter Z1 U, ← Finset.sdiff_union_inter Z2 U, h1, h2]
  · intro p hp; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp; refine ⟨p.1 ∪ p.2, Finset.mem_univ _, ?_⟩
    ext i
    · simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
      · rintro ⟨h1 | h2, hn⟩; exact h1; exact (hn (hp.2 h2)).elim
      · intro h1; exact ⟨Or.inl h1, by have := hp.1 h1; simpa using this⟩
    · simp only [Finset.mem_inter, Finset.mem_union]; constructor
      · rintro ⟨h1 | h2, hi⟩
        · have := hp.1 h1; simp [hi] at this
        · exact h2
      · intro h2; exact ⟨Or.inr h2, hp.2 h2⟩
  · intro Z _; rw [Finset.sdiff_union_inter]
private lemma avg_c_eq_conv {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) : avg (fun z => fh (fun x => a x * a (x ∆ z)) U ^ 2) = ∑ T : Finset (Fin n), fh a T ^ 2 * fh a (T ∆ U) ^ 2 := by
  let hU : (Fin n → Bool) → ℝ := fun z => fh (fun x => a x * a (x ∆ z)) U
  change avg (fun z => hU z ^ 2) = _; rw [← parseval hU]; have hR : ∀ R : Finset (Fin n), fh hU R ^ 2 = fh a (R ∆ U) ^ 2 * fh a R ^ 2 := fun R => by dsimp [hU]; rw [fh_hU_coeff]; ring
  simp_rw [hR]; exact Finset.sum_bij (fun R _ => R ∆ U) (fun _ _ => Finset.mem_univ _)
    (fun r1 _ r2 _ h => by have := congrArg (· ∆ U) h; simpa using this)
    (fun T _ => ⟨T ∆ U, Finset.mem_univ _, by simp⟩) (fun R _ => by simp)
private lemma sum_avg_c_eq_one {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha1 : avg (fun x => a x ^ 2) = 1) : ∑ U : Finset (Fin n), avg (fun z => fh (fun x => a x * a (x ∆ z)) U ^ 2) = 1 := by
  simp_rw [avg_c_eq_conv]; rw [Finset.sum_comm]
  have hT : ∀ T : Finset (Fin n), ∑ U : Finset (Fin n), fh a T ^ 2 * fh a (T ∆ U) ^ 2 = fh a T ^ 2 := fun T => by
    rw [← Finset.mul_sum]; have hbij : ∑ U : Finset (Fin n), fh a (T ∆ U) ^ 2 = ∑ S : Finset (Fin n), fh a S ^ 2 := Finset.sum_bij (fun U _ => T ∆ U) (fun _ _ => Finset.mem_univ _)
        (fun u1 _ u2 _ h => by have := congrArg (T ∆ ·) h; simpa using this)
        (fun S _ => ⟨T ∆ S, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
    rw [hbij, parseval, ha1, mul_one]
  simp_rw [hT, parseval, ha1]
private lemma op1_2b_real {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha1 : avg (fun x => a x ^ 2) = 1) :
    let c z U := fh (fun x => a x * a (x ∆ z)) U ^ 2
    let Ez := (∑ U, negMulLog (avg (c · U))) - avg fun z => ∑ U, negMulLog (c z U)
    let S1 := ∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (c z U) (c (fl z j) U)
    let pz U (Z : Finset (Fin n)) := (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U
    let HZu := (∑ U, ∑ Z, negMulLog (pz U Z)) - ∑ U, ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))
    0 ≤ HZu ∧ HZu ≤ S1 - Ez := by
  intro c Ez S1 pz HZu; set HU := ∑ U : Finset (Fin n), ∑ Z : Finset (Fin n), negMulLog (pz U Z)
  have h2n_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := (by positivity); have hlog2n : log ((2 : ℝ)⁻¹ ^ n) = -(n : ℝ) * log 2 := (by rw [log_pow, log_inv]; ring)
  have hpz_sum_U : ∀ U : Finset (Fin n), ∑ Z : Finset (Fin n), pz U Z = avg (c · U) := fun U => by dsimp [pz, avg]; rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp fsetToBool (c · U)
  have hsum_avg : ∑ U : Finset (Fin n), avg (c · U) = 1 := sum_avg_c_eq_one a ha1
  have hHU_eq : HU = (avg fun z => ∑ U, negMulLog (c z U)) + (n : ℝ) * log 2 := by
    dsimp [HU, pz]; have hpt : ∀ U Z, negMulLog ((2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U) = (2 : ℝ)⁻¹ ^ n * negMulLog (c (fsetToBool Z) U) + (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U * ((n : ℝ) * log 2) := fun U Z => by rw [negMulLog_mul_pos h2n_pos (sq_nonneg _), hlog2n]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : ∑ U, ∑ Z, (2 : ℝ)⁻¹ ^ n * negMulLog (c (fsetToBool Z) U) = avg fun z => ∑ U, negMulLog (c z U) := (by rw [Finset.sum_comm]; unfold avg; rw [Finset.mul_sum, ← Equiv.sum_comp fsetToBool]; exact Finset.sum_congr rfl fun Z _ => (Finset.mul_sum _ _ _).symm)
    have h2 : ∑ U, ∑ Z, (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U * ((n : ℝ) * log 2) = (n : ℝ) * log 2 := (by simp_rw [← Finset.sum_mul]; change (∑ U, ∑ Z, pz U Z) * ((n : ℝ) * log 2) = _; simp_rw [hpz_sum_U]; rw [hsum_avg, one_mul]); rw [h1, h2]
  have hHzU_eq : HU - ∑ U, negMulLog (∑ Z, pz U Z) = (n : ℝ) * log 2 - Ez := (by simp_rw [hpz_sum_U]; rw [hHU_eq]; dsimp [Ez]; ring)
  have hHzj_eq : ∀ j : Fin n, HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) = log 2 - ∑ U, avg fun z => dPair (c z U) (c (fl z j) U) := fun j => by
    have hpair_Z : ∀ U : Finset (Fin n), ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) = (avg fun z => negMulLog ((c z U + c (fl z j) U) / 2)) + ((n : ℝ) - 1) * log 2 * avg (c · U) := fun U => by
      have h2sum : ∀ Z : Finset (Fin n), j ∉ Z → pz U Z + pz U (insert j Z) = (2 * (2 : ℝ)⁻¹ ^ n) * ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) := fun Z hj => by dsimp [pz]; rw [fsetToBool_insert j Z hj]; ring
      have h2pos : (0 : ℝ) < 2 * (2 : ℝ)⁻¹ ^ n := (by positivity); have hlog2 : log (2 * (2 : ℝ)⁻¹ ^ n) = (1 - (n : ℝ)) * log 2 := (by rw [log_mul (by norm_num) h2n_pos.ne', hlog2n]; ring)
      have hpt : ∀ Z ∈ Finset.univ.filter (fun Z : Finset (Fin n) => j ∉ Z), negMulLog (pz U Z + pz U (insert j Z)) = (2 * (2 : ℝ)⁻¹ ^ n) * negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) + ((n : ℝ) - 1) * log 2 * (pz U Z + pz U (insert j Z)) := fun Z hZ => by
        have hj := (Finset.mem_filter.mp hZ).2; rw [h2sum Z hj, negMulLog_mul_pos h2pos (by positivity), hlog2, ← h2sum Z hj]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      · have havg_split : avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2)) = (2 : ℝ)⁻¹ ^ n * ∑ Z : Finset (Fin n), negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) := by unfold avg; congr 1; exact (Equiv.sum_comp fsetToBool _).symm
        rw [havg_split]; have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (fun Z => negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2))).symm; simp only [not_not] at hsp
        have hbij : ∑ Z with j ∈ Z, negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) = ∑ Z with j ∉ Z, negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) := by
          rw [sum_filter_insert j]; refine Finset.sum_congr rfl fun Z hZ => ?_
          rw [fsetToBool_insert j Z (Finset.mem_filter.mp hZ).2, fl_fl, add_comm]
        rw [hsp, hbij]; ring
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← sum_filter_insert j (pz U)]
        have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (pz U); simp only [not_not] at hsp; rw [hsp, hpz_sum_U]
    simp_rw [hpair_Z, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsum_avg, mul_one, hHU_eq]
    have hS1j : ∑ U : Finset (Fin n), avg (fun z => dPair (c z U) (c (fl z j) U)) = (∑ U, avg fun z => negMulLog ((c z U + c (fl z j) U) / 2)) - avg (fun z => ∑ U, negMulLog (c z U)) := by
      rw [avg_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun U _ => ?_
      unfold dPair; rw [avg_sub]; congr 1
      have h1 : avg (fun z => (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) = (1 / 2 : ℝ) * (avg (fun z => negMulLog (c z U)) + avg (fun z => negMulLog (c (fl z j) U))) := (by rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring))
      rw [h1, avg_flip j (fun z => negMulLog (c z U))]; ring
    rw [hS1j]; ring
  have hhan_id : S1 - Ez = (HU - ∑ U, negMulLog (∑ Z, pz U Z)) - ∑ j : Fin n, (HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) := (by rw [hHzU_eq]; simp_rw [hHzj_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [S1]; ring)
  have hHZu_nn : 0 ≤ HZu := by
    dsimp [HZu]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun U _ => ?_
    rw [part_bij_U U (fun Z => negMulLog (pz U Z)), ← Finset.sum_sub_distrib]; exact Finset.sum_nonneg fun W _ => by linarith [negMulLog_sum_le U.powerset (fun T => pz U (W ∪ T)) (fun _ _ => by dsimp [pz]; positivity)]
  refine ⟨hHZu_nn, ?_⟩
  rw [hhan_id]
  have hrew_rhs : (HU - ∑ U, negMulLog (∑ Z, pz U Z)) - ∑ j : Fin n, (HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) = ∑ U : Finset (Fin n), (((∑ Z, negMulLog (pz U Z)) - negMulLog (∑ Z, pz U Z)) - ∑ j : Fin n, ((∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)))) := by
    dsimp [HU]
    have h1 : ∑ j : Fin n, ((∑ U, ∑ Z, negMulLog (pz U Z)) - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) = ∑ U, ∑ j : Fin n, ((∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) := (by simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_comm)
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [hrew_rhs]; dsimp [HZu]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun U _ => ?_
  suffices hU_bound : ∑ j : Fin n, ((∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) ≤ (∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) - negMulLog (∑ Z, pz U Z) by linarith
  let q : Finset (Fin n) → ℝ := fun W => if W ⊆ Uᶜ then ∑ T ∈ U.powerset, pz U (W ∪ T) else 0
  have hq_nn : ∀ W, 0 ≤ q W := fun W => by
    dsimp [q]; split_ifs
    · exact Finset.sum_nonneg fun _ _ => by dsimp [pz]; positivity
    · exact le_rfl
  have hq_sum : ∑ W, q W = ∑ Z, pz U Z := by
    dsimp [q]; rw [← Finset.sum_filter, show Finset.univ.filter (fun W : Finset (Fin n) => W ⊆ Uᶜ) = Uᶜ.powerset by ext W; simp]
    exact (part_bij_U U (pz U)).symm
  have hq_L : ∑ W, negMulLog (q W) = ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T)) := by
    have hpt : ∀ W : Finset (Fin n), negMulLog (q W) = if W ∈ Uᶜ.powerset then negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T)) else 0 := fun W => by dsimp [q]; by_cases h : W ⊆ Uᶜ <;> simp [h, Finset.mem_powerset, negMulLog]
    simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hhan_q := han_ineq_unnorm q hq_nn; dsimp only at hhan_q; rw [hq_sum, hq_L] at hhan_q; refine le_trans ?_ hhan_q
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hjU : j ∈ U
  · have hzero_j : (∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) = 0 := by
      have hsp : ∑ Z, negMulLog (pz U Z) = ∑ Z with j ∉ Z, (negMulLog (pz U Z) + negMulLog (pz U (insert j Z))) := by
        have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (fun Z => negMulLog (pz U Z))).symm; simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib]
      rw [hsp, ← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun Z hZ => ?_
      have hjZ := (Finset.mem_filter.mp hZ).2; have hhyp1 := hU_hyperplane a U (fsetToBool Z); have hhyp2 := hU_hyperplane a U (fsetToBool (insert j Z)); rw [fsetToBool_insert j Z hjZ, chi_flip, if_pos hjU] at hhyp2
      have hchi_sq : chi U (fsetToBool Z) = 1 ∨ chi U (fsetToBool Z) = -1 := by
        have h1 : chi U (fsetToBool Z) ^ 2 = 1 := (by unfold chi; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => sgn_sq _)
        rcases sq_eq_one_iff.mp h1 with h | h <;> [exact Or.inl h; exact Or.inr h]
      rcases hchi_sq with h1 | h1
      · rw [h1] at hhyp2; have h0 : fh (fun x => a x * a (x ∆ fl (fsetToBool Z) j)) U = 0 := by linarith
        have hp0 : pz U (insert j Z) = 0 := (by dsimp [pz, c]; rw [fsetToBool_insert j Z hjZ, h0]; ring); rw [hp0, add_zero, negMulLog_zero]; ring
      · rw [h1] at hhyp1; have h0 : fh (fun x => a x * a (x ∆ fsetToBool Z)) U = 0 := by linarith
        have hp0 : pz U Z = 0 := (by dsimp [pz, c]; rw [h0]; ring); rw [hp0, zero_add, negMulLog_zero]; ring
    rw [hzero_j]
    have hsp : ∑ W, negMulLog (q W) = ∑ W with j ∉ W, (negMulLog (q W) + negMulLog (q (insert j W))) := (by have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Finset (Fin n) => j ∉ W) (fun W => negMulLog (q W))).symm; simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib])
    rw [← hq_L, hsp, ← Finset.sum_sub_distrib]; exact Finset.sum_nonneg fun W _ => by linarith [negMulLog_add_le (hq_nn W) (hq_nn (insert j W))]
  · have hjUc : j ∈ Uᶜ := Finset.mem_compl.mpr hjU
    have hsp_p : (∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) = ∑ W ∈ (Uᶜ.erase j).powerset, ∑ T ∈ U.powerset, (negMulLog (pz U (W ∪ T)) + negMulLog (pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T)))) := by
      have hsp : ∑ Z, negMulLog (pz U Z) = ∑ Z with j ∉ Z, (negMulLog (pz U Z) + negMulLog (pz U (insert j Z))) := by
        have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (fun Z => negMulLog (pz U Z))).symm; simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib]
      rw [hsp, ← Finset.sum_sub_distrib, ← Finset.sum_product']
      refine Finset.sum_bij (fun Z _ => (Z \ U, Z ∩ U)) ?_ ?_ ?_ ?_
      · intro Z hZ; have hjZ := (Finset.mem_filter.mp hZ).2; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => hjZ (h ▸ (Finset.mem_sdiff.mp hi).1), Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2⟩, Finset.inter_subset_right⟩
      · intro Z1 _ Z2 _ heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
        rw [← Finset.sdiff_union_inter Z1 U, ← Finset.sdiff_union_inter Z2 U, h1, h2]
      · intro p hp; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
        refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩, ?_⟩
        · rcases Finset.mem_union.mp h with h1 | h2; exact (Finset.mem_erase.mp (hp.1 h1)).1 rfl; exact hjU (hp.2 h2)
        · ext i
          · simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
            · rintro ⟨h1 | h2, hn⟩; exact h1; exact (hn (hp.2 h2)).elim
            · intro h1; exact ⟨Or.inl h1, Finset.mem_compl.mp (Finset.mem_erase.mp (hp.1 h1)).2⟩
          · simp only [Finset.mem_inter, Finset.mem_union]; constructor
            · rintro ⟨h1 | h2, hi⟩; exact (Finset.mem_compl.mp (Finset.mem_erase.mp (hp.1 h1)).2 hi).elim; exact h2
            · intro h2; exact ⟨Or.inr h2, hp.2 h2⟩
      · intro Z _; rw [Finset.sdiff_union_inter]
    have hsp_q : (∑ W, negMulLog (q W)) - ∑ W with j ∉ W, negMulLog (q W + q (insert j W)) = ∑ W ∈ (Uᶜ.erase j).powerset, (negMulLog (q W) + negMulLog (q (insert j W)) - negMulLog (q W + q (insert j W))) := by
      have hsp : ∑ W, negMulLog (q W) = ∑ W with j ∉ W, (negMulLog (q W) + negMulLog (q (insert j W))) := (by have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Finset (Fin n) => j ∉ W) (fun W => negMulLog (q W))).symm; simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib])
      rw [hsp, ← Finset.sum_sub_distrib]
      symm; refine Finset.sum_subset (fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjW => (Finset.mem_erase.mp (Finset.mem_powerset.mp hW hjW)).1 rfl⟩) fun W hW hnot => ?_
      have hjW := (Finset.mem_filter.mp hW).2; have hnsub : ¬ W ⊆ Uᶜ := fun hsub => hnot (Finset.mem_powerset.mpr fun i hi => Finset.mem_erase.mpr ⟨fun h => hjW (h ▸ hi), hsub hi⟩)
      have hnsub2 : ¬ insert j W ⊆ Uᶜ := fun hsub => hnsub (fun i hi => hsub (Finset.mem_insert_of_mem hi)); dsimp [q]; rw [if_neg hnsub, if_neg hnsub2]; simp [negMulLog]
    rw [hsp_p, ← hq_L, hsp_q]; refine Finset.sum_le_sum fun W hW => ?_
    have hWsub : W ⊆ Uᶜ := fun i hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hW hi)).2; have hWsub2 : insert j W ⊆ Uᶜ := Finset.insert_subset_iff.mpr ⟨hjUc, hWsub⟩; have hqW : q W = ∑ T ∈ U.powerset, pz U (W ∪ T) := (by dsimp [q]; rw [if_pos hWsub])
    have hqWj : q (insert j W) = ∑ T ∈ U.powerset, pz U (insert j (W ∪ T)) := by dsimp [q]; rw [if_pos hWsub2]; exact Finset.sum_congr rfl fun T _ => by rw [Finset.insert_union]
    rw [hqW, hqWj]; have hconv := ent_pair_convex_unnorm (ι := {T : Finset (Fin n) // T ∈ U.powerset})
      (fun _ => (1 : ℝ)) (fun T => pz U (W ∪ T.1)) (fun T => pz U (insert j (W ∪ T.1)))
      (fun _ => zero_le_one) (fun _ => by dsimp [pz]; positivity) (fun _ => by dsimp [pz]; positivity)
    have hsu : ∀ g : Finset (Fin n) → ℝ, ∑ T : {T : Finset (Fin n) // T ∈ U.powerset}, g T.1 = ∑ T ∈ U.powerset, g T := fun g => Finset.sum_coe_sort U.powerset g; dsimp only at hconv; simp only [one_mul] at hconv
    rw [hsu (fun T => pz U (W ∪ T)), hsu (fun T => pz U (insert j (W ∪ T))), hsu (fun T => negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T)) - negMulLog (pz U (insert j (W ∪ T))))] at hconv
    have hneg_sum : ∑ T ∈ U.powerset, (negMulLog (pz U (W ∪ T)) + negMulLog (pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T)))) = -(∑ T ∈ U.powerset, (negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T)) - negMulLog (pz U (insert j (W ∪ T))))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hneg_sum, hconv]
private lemma op1_3a_decomp_and_bound {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha1 : avg (fun x => a x ^ 2) = 1) :
    let c z U := fh (fun x => a x * a (x ∆ z)) U ^ 2
    let S1 := ∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (c z U) (c (fl z j) U)
    let pz U (Z : Finset (Fin n)) := (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U
    let HZu := (∑ U, ∑ Z, negMulLog (pz U Z)) - ∑ U, ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))
    let V := 1 - fh a ∅ ^ 2; let I := ∑ j : Fin n, infC a j
    S1 - HZu ≤ (1 - ∑ U : Finset (Fin n), fh a U ^ 4) * log 2 + 2 * V * I ∧
    S1 ≤ 2 * log 2 * I + (2 - 2 * log 2) * ∑ j : Fin n, infC a j ^ 2 := by
  intro c S1 pz HZu V I
  let hU : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U z => fh (fun x => a x * a (x ∆ z)) U
  have hsum_sq : ∑ S : Finset (Fin n), fh a S ^ 2 = 1 := (by rw [parseval, ha1]); have h2n_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := (by positivity)
  have hS1_split : S1 = (∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) * log 2) + ∑ j : Fin n, ∑ U with j ∉ U, avg fun z => dPair (c z U) (c (fl z j) U) := by
    dsimp [S1]; rw [Finset.sum_comm]
    have hU_split : ∀ U : Finset (Fin n), ∑ j : Fin n, avg (fun z => dPair (c z U) (c (fl z j) U)) = (U.card : ℝ) * avg (c · U) * log 2 + ∑ j : Fin n with j ∉ U, avg (fun z => dPair (c z U) (c (fl z j) U)) := fun U => by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ∈ U)]; congr 1
      have hjin : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j ∈ U), avg (fun z => dPair (c z U) (c (fl z j) U)) = avg (c · U) * log 2 := fun j hj => by
        have hjU := (Finset.mem_filter.mp hj).2
        have hpt : ∀ z : Fin n → Bool, dPair (c z U) (c (fl z j) U) = ((c z U + c (fl z j) U) / 2) * log 2 := fun z => by
          have hh1 := hU_hyperplane a U z; have hh2 := hU_hyperplane a U (fl z j); rw [chi_flip, if_pos hjU] at hh2
          have hchi : chi U z = 1 ∨ chi U z = -1 := by
            have h1 : chi U z ^ 2 = 1 := (by unfold chi; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => sgn_sq _)
            rcases sq_eq_one_iff.mp h1 with h | h <;> [exact Or.inl h; exact Or.inr h]
          have hkill : c z U = 0 ∨ c (fl z j) U = 0 := by
            rcases hchi with h1 | h1
            · rw [h1] at hh2; exact Or.inr (by dsimp [c]; rw [show fh (fun x => a x * a (x ∆ fl z j)) U = 0 by linarith]; ring)
            · rw [h1] at hh1; exact Or.inl (by dsimp [c]; rw [show fh (fun x => a x * a (x ∆ z)) U = 0 by linarith]; ring)
          have hzero : ∀ x : ℝ, 0 ≤ x → dPair x 0 = (x / 2) * log 2 := fun x hx => by
            rcases hx.eq_or_lt with rfl | hxp
            · simp [dPair, negMulLog]
            · unfold dPair negMulLog; rw [add_zero, log_div hxp.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
          rcases hkill with h0 | h0
          · have hsym : dPair 0 (c (fl z j) U) = dPair (c (fl z j) U) 0 := by unfold dPair; rw [add_comm, add_comm (negMulLog 0)]
            rw [h0, zero_add, hsym]; exact hzero _ (sq_nonneg _)
          · rw [h0, add_zero]; exact hzero _ (sq_nonneg _)
        simp_rw [hpt]; have havg : avg (fun z => (c z U + c (fl z j) U) / 2 * log 2) = (log 2 / 2) * (avg (c · U) + avg (fun z => c (fl z j) U)) := (by rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring))
        rw [havg, avg_flip j (c · U)]; ring
      rw [Finset.sum_congr rfl hjin, Finset.sum_const, nsmul_eq_mul]; have hcard : (Finset.univ.filter fun j : Fin n => j ∈ U).card = U.card := (by congr 1; ext j; simp); rw [hcard]; ring
    simp_rw [hU_split, Finset.sum_add_distrib]; congr 1; simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  have hBout : ∑ j : Fin n, ∑ U with j ∉ U, avg (fun z => dPair (c z U) (c (fl z j) U)) ≤ 2 * ∑ j : Fin n, infC a j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    have hle1 : ∑ U with j ∉ U, avg (fun z => dPair (c z U) (c (fl z j) U)) ≤ 2 * ∑ U with j ∉ U, avg (fun z => ((hU U z - hU U (fl z j)) / 2) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun U _ => ?_
      rw [← avg_const_mul]; exact avg_mono fun z => dPair_sq_le (hU U z) (hU U (fl z j))
    have hsum_beta : ∑ U with j ∉ U, avg (fun z => ((hU U z - hU U (fl z j)) / 2) ^ 2) = infC a j ^ 2 := by
      have hU_b : ∀ U : Finset (Fin n), avg (fun z => ((hU U z - hU U (fl z j)) / 2) ^ 2) = ∑ R with j ∈ R, fh a (R ∆ U) ^ 2 * fh a R ^ 2 := fun U => by
        let β : (Fin n → Bool) → ℝ := fun z => (hU U z - hU U (fl z j)) / 2
        change avg (fun z => β z ^ 2) = _; rw [← parseval β]
        have hfh : ∀ R, fh β R = if j ∈ R then fh (hU U) R else 0 := fun R => by
          change avg (fun z => (hU U z - hU U (fl z j)) / 2 * chi R z) = _; have hsp : (fun z => (hU U z - hU U (fl z j)) / 2 * chi R z) = fun z => (1 / 2 : ℝ) * (hU U z * chi R z - hU U (fl z j) * chi R z) := funext fun _ => by ring
          rw [hsp, avg_const_mul, avg_sub]; change (1 / 2 : ℝ) * (fh (hU U) R - fh (fun z => hU U (fl z j)) R) = _; rw [fh_fl]; by_cases hjR : j ∈ R <;> simp [hjR]; ring
        have hsq : ∀ R, fh β R ^ 2 = if j ∈ R then fh a (R ∆ U) ^ 2 * fh a R ^ 2 else 0 := fun R => by
          rw [hfh R]; by_cases hjR : j ∈ R
          · simp only [hjR, ite_true]; dsimp [hU]; rw [fh_hU_coeff]; ring
          · simp [hjR]
        simp_rw [hsq, ← Finset.sum_filter]
      simp_rw [hU_b]; rw [Finset.sum_comm]
      have hR : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => j ∈ R), ∑ U with j ∉ U, fh a (R ∆ U) ^ 2 * fh a R ^ 2 = infC a j * fh a R ^ 2 := fun R hR => by
        have hjR := (Finset.mem_filter.mp hR).2; rw [← Finset.sum_mul]; congr 1; unfold infC; exact Finset.sum_bij (fun U _ => R ∆ U)
          (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjR, (Finset.mem_filter.mp hU).2]⟩)
          (fun u1 _ u2 _ h => by have := congrArg (R ∆ ·) h; simpa using this)
          (fun S hS => ⟨R ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjR, (Finset.mem_filter.mp hS).2]⟩, by simp⟩)
          (fun _ _ => rfl)
      rw [Finset.sum_congr rfl hR, ← Finset.mul_sum]; unfold infC; rw [sq]
    rw [hsum_beta] at hle1; exact hle1
  have hBin_id : ∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) * log 2 = 2 * log 2 * I - 2 * log 2 * ∑ j : Fin n, infC a j ^ 2 := by
    have hsum_card : ∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) = 2 * I - 2 * ∑ j : Fin n, infC a j ^ 2 := by
      have hcard_j : ∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) = ∑ j : Fin n, ∑ U with j ∈ U, avg (c · U) := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1
        exact_mod_cast congrArg Finset.card (by ext j; simp : U = Finset.univ.filter (fun j : Fin n => j ∈ U))
      rw [hcard_j]
      have hcoord : ∀ j : Fin n, ∑ U with j ∈ U, avg (c · U) = 2 * infC a j * (1 - infC a j) := fun j => by
        have hcomp : ∑ S with j ∉ S, fh a S ^ 2 = 1 - infC a j := (by have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => j ∈ S) (fun S => fh a S ^ 2); unfold infC; linarith); dsimp only [c]; simp_rw [avg_c_eq_conv]; rw [Finset.sum_comm]
        have hT : ∀ T : Finset (Fin n), ∑ U with j ∈ U, fh a T ^ 2 * fh a (T ∆ U) ^ 2 = if j ∈ T then fh a T ^ 2 * (1 - infC a j) else fh a T ^ 2 * infC a j := fun T => by
          rw [← Finset.mul_sum]; by_cases hjT : j ∈ T
          · rw [if_pos hjT]; congr 1; rw [← hcomp]
            exact Finset.sum_bij (fun U _ => T ∆ U)
              (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hU).2]⟩)
              (fun u1 _ u2 _ h => by have := congrArg (T ∆ ·) h; simpa using this)
              (fun S hS => ⟨T ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hS).2]⟩, by simp⟩) (fun _ _ => rfl)
          · rw [if_neg hjT]; congr 1; unfold infC
            exact Finset.sum_bij (fun U _ => T ∆ U)
              (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hU).2]⟩)
              (fun u1 _ u2 _ h => by have := congrArg (T ∆ ·) h; simpa using this)
              (fun S hS => ⟨T ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hS).2]⟩, by simp⟩) (fun _ _ => rfl)
        simp_rw [hT, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => j ∈ T)]
        have h1 : ∑ T with j ∈ T, (if j ∈ T then fh a T ^ 2 * (1 - infC a j) else fh a T ^ 2 * infC a j) = infC a j * (1 - infC a j) := (by rw [Finset.sum_congr rfl fun T hT => if_pos (Finset.mem_filter.mp hT).2, ← Finset.sum_mul]; rfl)
        have h2 : ∑ T with j ∉ T, (if j ∈ T then fh a T ^ 2 * (1 - infC a j) else fh a T ^ 2 * infC a j) = (1 - infC a j) * infC a j := (by rw [Finset.sum_congr rfl fun T hT => if_neg (Finset.mem_filter.mp hT).2, ← Finset.sum_mul, hcomp]); rw [h1, h2]; ring
      simp_rw [hcoord, show ∀ j : Fin n, 2 * infC a j * (1 - infC a j) = 2 * infC a j - 2 * infC a j ^ 2 from fun _ => by ring]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hsum_card]; ring
  have hS1_quad : S1 ≤ 2 * log 2 * I + (2 - 2 * log 2) * ∑ j : Fin n, infC a j ^ 2 := (by linarith)
  have hHZu_split : (∑ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) * log 2) - HZu ≤ (1 - ∑ U : Finset (Fin n), fh a U ^ 4) * log 2 + (2 * V * I - 2 * ∑ j : Fin n, infC a j ^ 2) := by
    have hHZu_U : HZu = ∑ U : Finset (Fin n), ∑ W ∈ Uᶜ.powerset, ((∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T))) - negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) := by
      dsimp [HZu]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun U _ => ?_
      rw [part_bij_U U (fun Z => negMulLog (pz U Z)), ← Finset.sum_sub_distrib]
    rw [hHZu_U, ← Finset.sum_sub_distrib]
    have hU_bound : ∀ U : Finset (Fin n), (U.card : ℝ) * avg (c · U) * log 2 - ∑ W ∈ Uᶜ.powerset, ((∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T))) - negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) ≤ (if U = ∅ then 0 else avg (c · U) * log 2) + (if U = ∅ then 0 else ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 *
          (4 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) / (U.card : ℝ))) := fun U => by
      by_cases hU0 : U = ∅
      · subst hU0; simp [pz, Finset.powerset_empty]
      · rw [if_neg hU0, if_neg hU0]
        have hUpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
        have hpivot : ∀ i0 ∈ U, (U.card : ℝ) * avg (c · U) * log 2 - ∑ W ∈ Uᶜ.powerset, ((∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T))) - negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) ≤ avg (c · U) * log 2 + 2 * ∑ j ∈ U.erase i0, ∑ R : Finset (Fin n) with (i0 ∈ R) ≠ (j ∈ R), fh a R ^ 2 * fh a (R ∆ U) ^ 2 := fun i0 hi0 => by
          let U' := U.erase i0
          have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hi0; have hU'card_r : (U'.card : ℝ) = (U.card : ℝ) - 1 := (by rw [hU'card, Nat.cast_sub (Nat.succ_le_of_lt hUpos)]; simp)
          let lift : Finset (Fin n) → Finset (Fin n) := fun T' => if Even T'.card then T' else insert i0 T'
          have hodd_zero : ∀ W ∈ Uᶜ.powerset, ∀ T ∈ U.powerset, ¬ Even T.card → pz U (W ∪ T) = 0 := fun W hW T hT hodd => by
            have hhh := hU_hyperplane a U (fsetToBool (W ∪ T))
            have hinter : U ∩ (W ∪ T) = T := by
              ext x; simp only [Finset.mem_inter, Finset.mem_union]; constructor
              · rintro ⟨hxU, hxW | hxT⟩
                · exact ((Finset.mem_compl.mp (Finset.mem_powerset.mp hW hxW)) hxU).elim
                · exact hxT
              · intro hxT; exact ⟨Finset.mem_powerset.mp hT hxT, Or.inr hxT⟩
            rw [chi_fsetToBool_eq, hinter, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)] at hhh; dsimp [pz, c]; rw [show fh (fun x => a x * a (x ∆ fsetToBool (W ∪ T))) U = 0 by linarith]; ring
          have heven_bij : ∀ (W : Finset (Fin n)) (G : Finset (Fin n) → ℝ), (∀ T ∈ U.powerset, ¬ Even T.card → G T = 0) → ∑ T ∈ U.powerset, G T = ∑ T' ∈ U'.powerset, G (lift T') := fun W G hG0 => by
            rw [← Finset.sum_filter_add_sum_filter_not U.powerset (fun T => Even T.card)]; have hzero : ∑ T ∈ U.powerset.filter (fun T => ¬ Even T.card), G T = 0 := Finset.sum_eq_zero fun T hT => hG0 T (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2
            rw [hzero, add_zero]; symm
            refine Finset.sum_bij (fun T' _ => lift T') ?_ ?_ ?_ (fun _ _ => rfl)
            · intro T' hT'; have hsub : T' ⊆ U' := Finset.mem_powerset.mp hT'
              have hi0T' : i0 ∉ T' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl; rw [Finset.mem_filter, Finset.mem_powerset]; dsimp [lift]; split_ifs with hev
              · exact ⟨hsub.trans (Finset.erase_subset i0 U), hev⟩
              · exact ⟨Finset.insert_subset_iff.mpr ⟨hi0, hsub.trans (Finset.erase_subset i0 U)⟩, by rw [Finset.card_insert_of_notMem hi0T']; exact (Nat.not_even_iff_odd.mp hev).add_one⟩
            · intro T1 h1 T2 h2 heq
              have hi1 : i0 ∉ T1 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp h1 h)).1 rfl; have hi2 : i0 ∉ T2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp h2 h)).1 rfl
              have her : ∀ T, i0 ∉ T → (lift T).erase i0 = T := fun T hi => by dsimp [lift]; split_ifs; exact Finset.erase_eq_of_notMem hi; exact Finset.erase_insert hi
              have := congrArg (fun S => S.erase i0) heq; rwa [her T1 hi1, her T2 hi2] at this
            · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTU, hev⟩
              refine ⟨T.erase i0, Finset.mem_powerset.mpr (Finset.erase_subset_erase i0 (Finset.mem_powerset.mp hTU)), ?_⟩
              dsimp [lift]; by_cases hi : i0 ∈ T
              · have hodd : ¬ Even (T.erase i0).card := by
                  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨i0, hi⟩; rw [Finset.card_erase_of_mem hi]; rcases hev with ⟨k, hk⟩; have hk1 : 1 ≤ k := (by omega)
                  intro ⟨m, hm⟩; omega
                rw [if_neg hodd, Finset.insert_erase hi]
              · rw [Finset.erase_eq_of_notMem hi, if_pos hev]
          have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ U'.card := (by positivity)
          have hW_id : ∀ W ∈ Uᶜ.powerset,
              let F (T' : Finset (Fin n)) := pz U (W ∪ lift T')
              let μ (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ U'.card * ∑ T' ∈ U'.powerset, G T'
              ((∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T))) - negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) =
              (U'.card : ℝ) * log 2 * (∑ T ∈ U.powerset, pz U (W ∪ T)) - (2 : ℝ) ^ U'.card * (negMulLog (μ F) - μ (fun T' => negMulLog (F T'))) := fun W hW => by
            intro F μ
            have h1 : ∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T)) = ∑ T' ∈ U'.powerset, negMulLog (F T') := heven_bij W (fun T => negMulLog (pz U (W ∪ T))) fun T hT hodd => by rw [hodd_zero W hW T hT hodd, negMulLog_zero]
            have h2 : ∑ T ∈ U.powerset, pz U (W ∪ T) = ∑ T' ∈ U'.powerset, F T' := heven_bij W (fun T => pz U (W ∪ T)) fun T hT hodd => hodd_zero W hW T hT hodd
            have hsum_eq : ∑ T' ∈ U'.powerset, F T' = (2 : ℝ) ^ U'.card * μ F := (by dsimp [μ]; rw [inv_pow]; field_simp [h2u_pos.ne'])
            have hsumL_eq : ∑ T' ∈ U'.powerset, negMulLog (F T') = (2 : ℝ) ^ U'.card * μ (fun T' => negMulLog (F T')) := (by dsimp [μ]; rw [inv_pow]; field_simp [h2u_pos.ne'])
            have hμ_nn : 0 ≤ μ F := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by dsimp [F, pz]; positivity)
            rw [h1, h2, hsumL_eq, hsum_eq, negMulLog_mul_pos h2u_pos hμ_nn, log_pow]; ring
          have hsum_pz : ∑ W ∈ Uᶜ.powerset, ∑ T ∈ U.powerset, pz U (W ∪ T) = avg (c · U) := (by rw [← part_bij_U U (pz U)]; dsimp [pz, avg]; rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp fsetToBool (c · U))
          have hW_bound : ∀ W ∈ Uᶜ.powerset,
              let F (T' : Finset (Fin n)) := pz U (W ∪ lift T')
              let μ (G : Finset (Fin n) → ℝ) := (2 : ℝ)⁻¹ ^ U'.card * ∑ T' ∈ U'.powerset, G T'
              (2 : ℝ) ^ U'.card * (negMulLog (μ F) - μ (fun T' => negMulLog (F T'))) ≤
              2 * ∑ j ∈ U', ∑ T ∈ U.powerset, (2 : ℝ)⁻¹ ^ n * ((hU U (fsetToBool (W ∪ T)) - hU U (fl (fl (fsetToBool (W ∪ T)) i0) j)) / 2) ^ 2 := fun W hW => by
            intro F μ
            have hten := ent_tensorize_powerset U' F (fun _ _ => by dsimp [F, pz]; positivity)
            have hmul := mul_le_mul_of_nonneg_left hten h2u_pos.le
            refine hmul.trans ?_; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
            have hcancel : (2 : ℝ) ^ U'.card * μ (fun T' => dPair (F T') (F (T' ∆ {j}))) = ∑ T' ∈ U'.powerset, dPair (F T') (F (T' ∆ {j})) := (by dsimp [μ]; rw [inv_pow]; field_simp [h2u_pos.ne']); rw [hcancel]
            have hodd_fl : ∀ T ∈ U.powerset, ¬ Even T.card → (2 : ℝ)⁻¹ ^ n * ((hU U (fsetToBool (W ∪ T)) - hU U (fl (fl (fsetToBool (W ∪ T)) i0) j)) / 2) ^ 2 = 0 := fun T hT hodd => by
              have h1 : hU U (fsetToBool (W ∪ T)) = 0 := by
                have hz := hodd_zero W hW T hT hodd; dsimp [pz, c] at hz; dsimp [hU]
                rcases mul_eq_zero.mp hz with h0 | h0
                · linarith
                · exact sq_eq_zero_iff.mp h0
              have h2 : hU U (fl (fl (fsetToBool (W ∪ T)) i0) j) = 0 := by
                have hhh := hU_hyperplane a U (fl (fl (fsetToBool (W ∪ T)) i0) j); have hjU : j ∈ U := (Finset.mem_erase.mp hj).2; rw [chi_flip, if_pos hjU, chi_flip, if_pos hi0, neg_neg] at hhh
                have hinter : U ∩ (W ∪ T) = T := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_union]; constructor
                  · rintro ⟨hxU, hxW | hxT⟩; exact ((Finset.mem_compl.mp (Finset.mem_powerset.mp hW hxW)) hxU).elim; exact hxT
                  · intro hxT; exact ⟨Finset.mem_powerset.mp hT hxT, Or.inr hxT⟩
                rw [chi_fsetToBool_eq, hinter, Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)] at hhh; dsimp [hU]; linarith
              rw [h1, h2]; ring
            rw [heven_bij W _ hodd_fl, Finset.mul_sum]; refine Finset.sum_le_sum fun T' hT' => ?_
            have hsubT' : T' ⊆ U' := Finset.mem_powerset.mp hT'; have hi0T' : i0 ∉ T' := fun h => (Finset.mem_erase.mp (hsubT' h)).1 rfl; have hj_ne : j ≠ i0 := (Finset.mem_erase.mp hj).1
            have hlift_fl : fsetToBool (W ∪ lift (T' ∆ {j})) = fl (fl (fsetToBool (W ∪ lift T')) i0) j := by
              have hpar : Even (T' ∆ {j}).card ↔ ¬ Even T'.card := by
                by_cases hjT' : j ∈ T'
                · have hsd : T' ∆ {j} = T'.erase j := by ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT']
                  rw [hsd, Finset.card_erase_of_mem hjT']; have hpos : 1 ≤ T'.card := Finset.card_pos.mpr ⟨j, hjT'⟩
                  constructor
                  · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
                  · intro h; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩; exact ⟨k, by omega⟩
                · have hsd : T' ∆ {j} = insert j T' := by ext x; by_cases hx : x = j <;> simp [Finset.mem_symmDiff, hx, hjT']
                  rw [hsd, Finset.card_insert_of_notMem hjT']
                  constructor
                  · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
                  · intro h; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
              have hi0W : i0 ∉ W := fun h => (Finset.mem_compl.mp (Finset.mem_powerset.mp hW h)) hi0; have hjW : j ∉ W := fun h => (Finset.mem_compl.mp (Finset.mem_powerset.mp hW h)) (Finset.mem_erase.mp hj).2
              ext x; simp only [fsetToBool, fl]; by_cases hxj : x = j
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
            have hd_scale : dPair (F T') (F (T' ∆ {j})) = (2 : ℝ)⁻¹ ^ n * dPair (c (fsetToBool (W ∪ lift T')) U) (c (fl (fl (fsetToBool (W ∪ lift T')) i0) j) U) := by
              dsimp [F, pz]; rw [hlift_fl]; unfold dPair
              rw [show ((2 : ℝ)⁻¹ ^ n * c (fsetToBool (W ∪ lift T')) U + (2 : ℝ)⁻¹ ^ n * c (fl (fl (fsetToBool (W ∪ lift T')) i0) j) U) / 2 = (2 : ℝ)⁻¹ ^ n * ((c (fsetToBool (W ∪ lift T')) U + c (fl (fl (fsetToBool (W ∪ lift T')) i0) j) U) / 2) by ring,
                negMulLog_mul_pos h2n_pos (by positivity), negMulLog_mul_pos h2n_pos (sq_nonneg _), negMulLog_mul_pos h2n_pos (sq_nonneg _)]; ring
            rw [hd_scale]; have hdp := dPair_sq_le (hU U (fsetToBool (W ∪ lift T'))) (hU U (fl (fl (fsetToBool (W ∪ lift T')) i0) j)); have hmul2 := mul_le_mul_of_nonneg_left hdp h2n_pos.le; linarith
          have hsum_fl_parseval : ∀ j ∈ U', ∑ W ∈ Uᶜ.powerset, ∑ T ∈ U.powerset, (2 : ℝ)⁻¹ ^ n * ((hU U (fsetToBool (W ∪ T)) - hU U (fl (fl (fsetToBool (W ∪ T)) i0) j)) / 2) ^ 2 = ∑ R : Finset (Fin n) with (i0 ∈ R) ≠ (j ∈ R), fh a R ^ 2 * fh a (R ∆ U) ^ 2 := fun j hj => by
            rw [← part_bij_U U (fun Z => (2 : ℝ)⁻¹ ^ n * ((hU U (fsetToBool Z) - hU U (fl (fl (fsetToBool Z) i0) j)) / 2) ^ 2)]; rw [← Finset.mul_sum, Equiv.sum_comp fsetToBool (fun z => ((hU U z - hU U (fl (fl z i0) j)) / 2) ^ 2)]
            let δ : (Fin n → Bool) → ℝ := fun z => (hU U z - hU U (fl (fl z i0) j)) / 2
            change avg (fun z => δ z ^ 2) = _; rw [← parseval δ]
            have hfhδ : ∀ R : Finset (Fin n), fh δ R = if (i0 ∈ R) ≠ (j ∈ R) then fh (hU U) R else 0 := fun R => by
              change avg (fun z => (hU U z - hU U (fl (fl z i0) j)) / 2 * chi R z) = _; have hsp : (fun z => (hU U z - hU U (fl (fl z i0) j)) / 2 * chi R z) = fun z => (1 / 2 : ℝ) * (hU U z * chi R z - hU U (fl (fl z i0) j) * chi R z) := funext fun _ => by ring
              rw [hsp, avg_const_mul, avg_sub]; change (1 / 2 : ℝ) * (fh (hU U) R - fh (fun z => hU U (fl (fl z i0) j)) R) = _
              have hfl2 : fh (fun z => hU U (fl (fl z i0) j)) R = if (i0 ∈ R) ≠ (j ∈ R) then -fh (hU U) R else fh (hU U) R := by
                have h1 := fh_fl (fun z => hU U (fl z j)) i0 R; rw [fh_fl] at h1
                by_cases hi : i0 ∈ R <;> by_cases hjR : j ∈ R
                · simp only [hi, hjR, ite_true, ne_eq, not_true_eq_false, neg_neg] at h1 ⊢; exact h1
                · simp only [hi, hjR, ite_true, ite_false, ne_eq, eq_iff_iff, true_iff, not_false_eq_true] at h1 ⊢; exact h1
                · simp only [hi, hjR, ite_true, ite_false, ne_eq, eq_iff_iff, false_iff, not_true_eq_false, not_false_eq_true] at h1 ⊢; exact h1
                · simp only [hi, hjR, ite_false, ne_eq, not_true_eq_false] at h1 ⊢; exact h1
              rw [hfl2]; split_ifs <;> ring
            have hsq : ∀ R : Finset (Fin n), fh δ R ^ 2 = if (i0 ∈ R) ≠ (j ∈ R) then fh a R ^ 2 * fh a (R ∆ U) ^ 2 else 0 := fun R => by
              rw [hfhδ R]; split_ifs
              · dsimp [hU]; rw [fh_hU_coeff]; ring
              · ring
            rw [Finset.sum_congr rfl fun R _ => hsq R, ← Finset.sum_filter]
          have hsum_W := Finset.sum_congr rfl hW_id
          conv_rhs at hsum_W => rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_pz]
          have hW_le := Finset.sum_le_sum hW_bound
          conv_rhs at hW_le => rw [← Finset.mul_sum, Finset.sum_comm]
          rw [Finset.sum_congr rfl hsum_fl_parseval] at hW_le; rw [hsum_W, hU'card_r]; linarith
        have havg_piv := Finset.sum_le_sum hpivot; rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at havg_piv
        have hcount : ∑ i0 ∈ U, ∑ j ∈ U.erase i0, ∑ R : Finset (Fin n) with (i0 ∈ R) ≠ (j ∈ R), fh a R ^ 2 * fh a (R ∆ U) ^ 2 = ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (2 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ)) := by
          simp_rw [Finset.sum_filter]
          have hswap : ∀ i0 ∈ U, ∑ j ∈ U.erase i0, ∑ R : Finset (Fin n), (if (i0 ∈ R) ≠ (j ∈ R) then fh a R ^ 2 * fh a (R ∆ U) ^ 2 else 0) = ∑ R : Finset (Fin n), ∑ j ∈ U.erase i0, if (i0 ∈ R) ≠ (j ∈ R) then fh a R ^ 2 * fh a (R ∆ U) ^ 2 else 0 := fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun R _ => ?_
          have hA : U ∩ R = R \ (R ∆ U) := by ext x; by_cases hxR : x ∈ R <;> by_cases hxU : x ∈ U <;> simp [hxR, hxU]
          have hB : U \ R = (R ∆ U) \ R := by ext x; by_cases hxR : x ∈ R <;> by_cases hxU : x ∈ U <;> simp [hxR, hxU]
          have hterm : ∑ i0 ∈ U, ∑ j ∈ U.erase i0, (if (i0 ∈ R) ≠ (j ∈ R) then fh a R ^ 2 * fh a (R ∆ U) ^ 2 else 0) = fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (∑ i0 ∈ U, ∑ j ∈ U.erase i0, if (i0 ∈ R) ≠ (j ∈ R) then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i0 _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          rw [hterm]; congr 1
          have hinner : ∀ i0 ∈ U, (∑ j ∈ U.erase i0, if (i0 ∈ R) ≠ (j ∈ R) then (1 : ℝ) else 0) = if i0 ∈ R then ((U \ R).card : ℝ) else ((U ∩ R).card : ℝ) := fun i0 hi0 => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            by_cases hiR : i0 ∈ R
            · rw [if_pos hiR]; exact_mod_cast congrArg Finset.card (by
                ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff]; constructor
                · rintro ⟨⟨_, hjU⟩, hne⟩; exact ⟨hjU, fun hjR => hne (by simp [hiR, hjR])⟩
                · rintro ⟨hjU, hjR⟩; exact ⟨⟨fun h => hjR (h ▸ hiR), hjU⟩, by simp [hiR, hjR]⟩ :
                (U.erase i0).filter (fun j => (i0 ∈ R) ≠ (j ∈ R)) = U \ R)
            · rw [if_neg hiR]; exact_mod_cast congrArg Finset.card (by
                ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; constructor
                · rintro ⟨⟨_, hjU⟩, hne⟩; exact ⟨hjU, by by_contra hjR; exact hne (by simp [hiR, hjR])⟩
                · rintro ⟨hjU, hjR⟩; exact ⟨⟨fun h => hiR (h ▸ hjR), hjU⟩, by simp [hiR, hjR]⟩ :
                (U.erase i0).filter (fun j => (i0 ∈ R) ≠ (j ∈ R)) = U ∩ R)
          rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter_add_sum_filter_not U (fun i0 => i0 ∈ R)]
          have h1 : ∑ i0 ∈ U.filter (· ∈ R), (if i0 ∈ R then ((U \ R).card : ℝ) else ((U ∩ R).card : ℝ)) = ((U ∩ R).card : ℝ) * ((U \ R).card : ℝ) := (by rw [Finset.sum_congr rfl fun i0 h => if_pos (Finset.mem_filter.mp h).2, Finset.sum_const, nsmul_eq_mul]; congr 2)
          have h2 : ∑ i0 ∈ U.filter (· ∉ R), (if i0 ∈ R then ((U \ R).card : ℝ) else ((U ∩ R).card : ℝ)) = ((U \ R).card : ℝ) * ((U ∩ R).card : ℝ) := by
            rw [Finset.sum_congr rfl fun i0 h => if_neg (Finset.mem_filter.mp h).2, Finset.sum_const, nsmul_eq_mul]; congr 1
            exact_mod_cast congrArg Finset.card (by ext x; simp [Finset.mem_sdiff] : U.filter (· ∉ R) = U \ R)
          rw [h1, h2, hA, hB]; ring
        rw [hcount] at havg_piv; have hUc_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUpos; have hdiv := div_le_div_of_nonneg_right havg_piv hUc_pos.le
        have hL : (U.card : ℝ) * ((U.card : ℝ) * avg (c · U) * log 2 - ∑ W ∈ Uᶜ.powerset, ((∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T))) - negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T)))) / (U.card : ℝ) = (U.card : ℝ) * avg (c · U) * log 2 - ∑ W ∈ Uᶜ.powerset, ((∑ T ∈ U.powerset, negMulLog (pz U (W ∪ T))) - negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) := by
          field_simp [hUc_pos.ne']
        have hR : ((U.card : ℝ) * (avg (c · U) * log 2) + 2 * ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (2 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ))) / (U.card : ℝ) = avg (c · U) * log 2 + ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (4 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) / (U.card : ℝ)) := by
          rw [add_div, mul_div_cancel_left₀ _ hUc_pos.ne', Finset.mul_sum, Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun R _ => by ring
        rw [hL, hR] at hdiv; exact hdiv
    refine (Finset.sum_le_sum fun U _ => hU_bound U).trans ?_
    rw [Finset.sum_add_distrib]
    have hUnz : ∑ U : Finset (Fin n), (if U = ∅ then 0 else avg (c · U) * log 2) = (1 - ∑ U : Finset (Fin n), fh a U ^ 4) * log 2 := by
      have hsp := Finset.add_sum_erase Finset.univ (fun U : Finset (Fin n) => avg (c · U)) (Finset.mem_univ ∅)
      have hfilt : ∑ U : Finset (Fin n), (if U = ∅ then 0 else avg (c · U) * log 2) = ∑ U ∈ Finset.univ.erase ∅, avg (c · U) * log 2 := (by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), if_pos rfl, zero_add]; exact Finset.sum_congr rfl fun U hU => if_neg (Finset.mem_erase.mp hU).1)
      have h0 : avg (c · ∅) = ∑ U : Finset (Fin n), fh a U ^ 4 := (by rw [avg_c_eq_conv]; refine Finset.sum_congr rfl fun T _ => by rw [show T ∆ ∅ = T by ext x; simp [Finset.mem_symmDiff]]; ring)
      rw [show ∑ U : Finset (Fin n), avg (c · U) = 1 from sum_avg_c_eq_one a ha1, h0] at hsp; rw [hfilt, ← Finset.sum_mul, show ∑ U ∈ Finset.univ.erase ∅, avg (c · U) = 1 - ∑ U : Finset (Fin n), fh a U ^ 4 by linarith]
    have huP_le : ∑ U : Finset (Fin n), (if U = ∅ then 0 else ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (4 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) / (U.card : ℝ))) ≤ 2 * V * I - 2 * ∑ j : Fin n, infC a j ^ 2 := by
      have hU_to_pair : ∑ U : Finset (Fin n), (if U = ∅ then 0 else ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (4 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) / (U.card : ℝ))) = ∑ R : Finset (Fin n), ∑ S : Finset (Fin n), if R = S then 0 else
            fh a R ^ 2 * fh a S ^ 2 * (4 * ((R \ S).card : ℝ) * ((S \ R).card : ℝ) / ((R ∆ S).card : ℝ)) := by
        have h1 : ∀ U : Finset (Fin n), (if U = ∅ then 0 else ∑ R : Finset (Fin n), fh a R ^ 2 * fh a (R ∆ U) ^ 2 * (4 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) / (U.card : ℝ))) = ∑ R : Finset (Fin n), if U = ∅ then 0 else fh a R ^ 2 * fh a (R ∆ U) ^ 2 *
              (4 * ((R \ (R ∆ U)).card : ℝ) * (((R ∆ U) \ R).card : ℝ) / (U.card : ℝ)) := fun U => by split_ifs <;> simp
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ => ?_
        refine Finset.sum_bij (fun U _ => R ∆ U) (fun _ _ => Finset.mem_univ _)
          (fun u1 _ u2 _ h => by have := congrArg (R ∆ ·) h; simpa using this)
          (fun S _ => ⟨R ∆ S, Finset.mem_univ _, by simp⟩) fun U _ => ?_
        have heq : U = ∅ ↔ R = R ∆ U := by
          constructor
          · rintro rfl; exact (symmDiff_bot R).symm
          · intro h; have := congrArg (R ∆ ·) h; simp only [symmDiff_self, symmDiff_symmDiff_cancel_left] at this; exact this.symm
        by_cases hU : U = ∅
        · rw [if_pos hU, if_pos (heq.mp hU)]
        · rw [if_neg hU, if_neg (mt heq.mpr hU), symmDiff_symmDiff_cancel_left]
      rw [hU_to_pair]
      have hpt : ∀ R S : Finset (Fin n), (if R = S then 0 else fh a R ^ 2 * fh a S ^ 2 * (4 * ((R \ S).card : ℝ) * ((S \ R).card : ℝ) / ((R ∆ S).card : ℝ))) ≤ if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R.card : ℝ) + (S.card : ℝ) - 2 * ((R ∩ S).card : ℝ)) := fun R S => by
        by_cases hRS : R = S
        · rw [if_pos hRS]; split_ifs
          · exact le_rfl
          · have : (R.card : ℝ) + (R.card : ℝ) - 2 * ((R ∩ R).card : ℝ) = 0 := by simp; ring
            rw [hRS]; rw [show (S.card : ℝ) + (S.card : ℝ) - 2 * ((S ∩ S).card : ℝ) = 0 by simp; ring, mul_zero]
        · rw [if_neg hRS]
          by_cases hemp : R = ∅ ∨ S = ∅
          · rw [if_pos hemp]; rcases hemp with rfl | rfl <;> simp
          · rw [if_neg hemp]
            have hsd_card : ((R ∆ S).card : ℝ) = ((R \ S).card : ℝ) + ((S \ R).card : ℝ) := (by rw [Finset.symmDiff_def, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1), Nat.cast_add])
            have hsd_eq : ((R \ S).card : ℝ) + ((S \ R).card : ℝ) = (R.card : ℝ) + (S.card : ℝ) - 2 * ((R ∩ S).card : ℝ) := by
              have h1 : (R \ S).card + (R ∩ S).card = R.card := Finset.card_sdiff_add_card_inter R S; have h2 : (S \ R).card + (S ∩ R).card = S.card := Finset.card_sdiff_add_card_inter S R; rw [Finset.inter_comm] at h2
              have h1r : ((R \ S).card : ℝ) + ((R ∩ S).card : ℝ) = (R.card : ℝ) := (by exact_mod_cast h1); have h2r : ((S \ R).card : ℝ) + ((R ∩ S).card : ℝ) = (S.card : ℝ) := (by exact_mod_cast h2); linarith
            have hpos : 0 < ((R ∆ S).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (by intro h; exact hRS (symmDiff_eq_bot.mp h))))
            have ham : 4 * ((R \ S).card : ℝ) * ((S \ R).card : ℝ) / ((R ∆ S).card : ℝ) ≤ ((R \ S).card : ℝ) + ((S \ R).card : ℝ) := (by rw [div_le_iff₀ hpos, hsd_card]; nlinarith [sq_nonneg (((R \ S).card : ℝ) - ((S \ R).card : ℝ))])
            rw [← hsd_eq]; exact mul_le_mul_of_nonneg_left ham (by positivity)
      refine (Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun S _ => hpt R S).trans ?_
      have heval : ∑ R : Finset (Fin n), ∑ S : Finset (Fin n), (if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R.card : ℝ) + (S.card : ℝ) - 2 * ((R ∩ S).card : ℝ))) = 2 * V * I - 2 * ∑ j : Fin n, infC a j ^ 2 := by
        have hV_sum : ∑ R : Finset (Fin n), (if R = ∅ then 0 else fh a R ^ 2) = V := by
          have h := Finset.add_sum_erase Finset.univ (fun R : Finset (Fin n) => fh a R ^ 2) (Finset.mem_univ ∅); rw [hsum_sq] at h
          have hf : ∑ R : Finset (Fin n), (if R = ∅ then 0 else fh a R ^ 2) = ∑ R ∈ Finset.univ.erase ∅, fh a R ^ 2 := (by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅), if_pos rfl, zero_add]; exact Finset.sum_congr rfl fun R hR => if_neg (Finset.mem_erase.mp hR).1)
          rw [hf]; dsimp [V]; linarith
        have hI_sum : ∑ R : Finset (Fin n), (if R = ∅ then 0 else fh a R ^ 2 * (R.card : ℝ)) = I := by
          have h1 : ∀ R : Finset (Fin n), (if R = ∅ then 0 else fh a R ^ 2 * (R.card : ℝ)) = (R.card : ℝ) * fh a R ^ 2 := fun R => by by_cases h : R = ∅ <;> simp [h, mul_comm]
          simp_rw [h1]; exact (sum_infC_eq_card a).symm
        have hinter_sum : ∑ R : Finset (Fin n), ∑ S : Finset (Fin n), (if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R ∩ S).card : ℝ)) = ∑ j : Fin n, infC a j ^ 2 := by
          have h1 : ∀ R S : Finset (Fin n), (if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R ∩ S).card : ℝ)) = ∑ j : Fin n, if j ∈ R ∧ j ∈ S then fh a R ^ 2 * fh a S ^ 2 else 0 := fun R S => by
            have h0 : (if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R ∩ S).card : ℝ)) = fh a R ^ 2 * fh a S ^ 2 * ((R ∩ S).card : ℝ) := by
              by_cases h : R = ∅ ∨ S = ∅
              · rw [if_pos h]; rcases h with rfl | rfl <;> simp
              · rw [if_neg h]
            rw [h0, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2; congr 1; ext j; simp
          simp_rw [h1]; rw [Finset.sum_congr rfl fun R _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hsep : ∀ R S : Finset (Fin n), (if j ∈ R ∧ j ∈ S then fh a R ^ 2 * fh a S ^ 2 else 0) = (if j ∈ R then fh a R ^ 2 else 0) * (if j ∈ S then fh a S ^ 2 else 0) := fun R S => by by_cases hR : j ∈ R <;> by_cases hS : j ∈ S <;> simp [hR, hS]
          simp_rw [hsep, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]; unfold infC; rw [sq]
        have hsplit3 : ∀ R S : Finset (Fin n), (if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R.card : ℝ) + (S.card : ℝ) - 2 * ((R ∩ S).card : ℝ))) = (if R = ∅ then 0 else fh a R ^ 2 * (R.card : ℝ)) * (if S = ∅ then 0 else fh a S ^ 2) + (if R = ∅ then 0 else fh a R ^ 2) * (if S = ∅ then 0 else fh a S ^ 2 * (S.card : ℝ)) -
            2 * (if R = ∅ ∨ S = ∅ then 0 else fh a R ^ 2 * fh a S ^ 2 * ((R ∩ S).card : ℝ)) := fun R S => by
          by_cases hR : R = ∅ <;> by_cases hS : S = ∅ <;> simp [hR, hS]; ring
        simp_rw [hsplit3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hV_sum, hI_sum, hinter_sum]; ring
      rw [heval]
    rw [hUnz]; linarith
  exact ⟨by linarith, hS1_quad⟩
private lemma op1_3b_small_bias {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hp : (1 - |fh (sgn ∘ f) ∅|) / 2 ≤ 1 / 10) :
    let s := sgn ∘ f; let V := 1 - fh s ∅ ^ 2; let I := ∑ j : Fin n, infC s j
    2 * log 2 * V * (1 - V / 2) + 2 * V * I ≤ 2 * log 2 * I := by
  intro s V I; set p1 := (1 - |fh s ∅|) / 2
  have hfh_le : |fh s ∅| ≤ 1 := by
    have hsq : fh s ∅ ^ 2 ≤ 1 := (by have h1 : ∑ S : Finset (Fin n), fh s S ^ 2 = 1 := (by rw [parseval]; simp [s, sgn_sq, avg_const]); rw [← h1]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)); exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hp0 : 0 ≤ p1 := (by dsimp [p1]; linarith); have hV_eq : V = 4 * p1 * (1 - p1) := (by have hab : fh s ∅ ^ 2 = |fh s ∅| ^ 2 := (sq_abs _).symm; dsimp [V, p1] at hab ⊢; nlinarith); have hI_nn : 0 ≤ I := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hp0.eq_or_lt with h0 | hp_pos
  · have hV0 : V = 0 := by rw [hV_eq, ← h0]; ring
    rw [hV0]; have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; nlinarith
  · have hlog2_gt : (0.6931471803 : ℝ) < log 2 := log_two_gt_d9
    have hlog2_lt : log 2 < (0.6931471808 : ℝ) := log_two_lt_d9; have hlog2_pos : 0 < log 2 := (by linarith); have hharp := harper_bias f
    have hI_lb : 2 * p1 * log (1 / p1) ≤ log 2 * I := (by have hrew : 2 * negMulLog p1 = 2 * p1 * log (1 / p1) := (by unfold negMulLog; rw [one_div, log_inv]; ring); rw [← hrew]; exact hharp); have hcoef_pos : 0 < log 2 - 4 * p1 * (1 - p1) := (by nlinarith)
    have hkey : 2 * log 2 ^ 2 * (1 - p1) * (1 - 2 * p1 * (1 - p1)) ≤ (log 2 - 4 * p1 * (1 - p1)) * log (1 / p1) := by
      have hlog_pow : ∀ (r : ℝ) (k m : ℕ), 0 < r → 0 < m → (2 : ℝ) ^ k < r ^ m → (k : ℝ) / (m : ℝ) * log 2 < log r := fun r k m hr hm hlt => by
        have hlg := log_lt_log (by positivity) hlt; rw [log_pow, log_pow] at hlg; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; rw [div_mul_eq_mul_div, div_lt_iff₀ hm_pos]; linarith
      have h_inv_ge : ∀ c : ℝ, 0 < c → p1 ≤ c → log (1 / c) ≤ log (1 / p1) := fun c hc hle => log_le_log (one_div_pos.mpr hc) (one_div_le_one_div_of_le hp_pos hle)
      by_cases h1 : p1 ≤ 1 / 20
      · have hl : 4 * log 2 < log (1 / p1) := by
          have h20 : (4 : ℝ) * log 2 < log (1 / (1 / 20 : ℝ)) := (by have := hlog_pow 20 4 1 (by norm_num) (by norm_num) (by norm_num); norm_num at this ⊢; linarith); linarith [h_inv_ge (1 / 20) (by norm_num) h1]
        have hprod_le : (1 - p1) * (1 - 2 * p1 * (1 - p1)) ≤ 1 := (by nlinarith); nlinarith [sq_nonneg (log 2)]
      · push Not at h1
        by_cases h2 : p1 ≤ 3 / 40
        · have hl : (11 / 3 : ℝ) * log 2 < log (1 / p1) := by
            have h40 := hlog_pow (40 / 3) 11 3 (by norm_num) (by norm_num) (by norm_num); have hinv : (1 : ℝ) / (3 / 40) = 40 / 3 := (by norm_num); have hcast : ((11 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = 11 / 3 := (by norm_num)
            rw [hcast] at h40; rw [← hinv] at h40; linarith [h_inv_ge (3 / 40) (by norm_num) h2]
          have hprod_le : (1 - p1) * (1 - 2 * p1 * (1 - p1)) ≤ 1 := (by nlinarith); nlinarith [sq_nonneg (log 2)]
        · push Not at h2
          by_cases h3 : p1 ≤ 7 / 80
          · have hl : (7 / 2 : ℝ) * log 2 < log (1 / p1) := by
              have h80 := hlog_pow (80 / 7) 7 2 (by norm_num) (by norm_num) (by norm_num); have hinv : (1 : ℝ) / (7 / 80) = 80 / 7 := (by norm_num); have hcast : ((7 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 7 / 2 := (by norm_num)
              rw [hcast] at h80; rw [← hinv] at h80; linarith [h_inv_ge (7 / 80) (by norm_num) h3]
            have hprod_le : (1 - p1) * (1 - 2 * p1 * (1 - p1)) ≤ 37 / 40 := (by nlinarith); nlinarith [sq_nonneg (log 2)]
          · push Not at h3
            have hl : (13 / 4 : ℝ) * log 2 < log (1 / p1) := by
              have h10 := hlog_pow 10 13 4 (by norm_num) (by norm_num) (by norm_num); have hinv : (1 : ℝ) / (1 / 10) = 10 := (by norm_num); have hcast : ((13 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 13 / 4 := (by norm_num)
              rw [hcast] at h10; rw [← hinv] at h10; linarith [h_inv_ge (1 / 10) (by norm_num) hp]
            have hprod_le : (1 - p1) * (1 - 2 * p1 * (1 - p1)) ≤ (73 / 80) * (674 / 800) := (by have ha : 1 - p1 ≤ 73 / 80 := (by linarith); have hb : 1 - 2 * p1 * (1 - p1) ≤ 674 / 800 := (by nlinarith); nlinarith); nlinarith [sq_nonneg (log 2)]
    have hmul_p := mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 4 * p1); have hmul_I := mul_le_mul_of_nonneg_left hI_lb hcoef_pos.le; have hcomb : 2 * log 2 ^ 2 * V * (1 - V / 2) ≤ (2 * log 2 - 2 * V) * (log 2 * I) := (by rw [hV_eq]; nlinarith)
    have hfinal : log 2 * (2 * log 2 * V * (1 - V / 2) + 2 * V * I) ≤ log 2 * (2 * log 2 * I) := (by linarith); exact le_of_mul_le_mul_left hfinal hlog2_pos
/-! ### Part 2: Theorem 2 (`P68-2A` — Universal Tsallis-`k` Hilbertian Metric on Every Finite Abelian Group `G`) -/
private noncomputable def expI (x : ℝ) : ℂ := (Complex.I * (x : ℂ)).exp
private lemma expI_add (x y : ℝ) : expI (x + y) = expI x * expI y := by unfold expI; push_cast; rw [mul_add, Complex.exp_add]
private lemma expI_neg (x : ℝ) : expI (-x) = star (expI x) := by unfold expI; rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
private lemma expI_zpow (x : ℝ) (m : ℤ) : expI x ^ m = expI ((m : ℝ) * x) := by unfold expI; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
private lemma expI_re (x : ℝ) : (expI x).re = Real.cos x := by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
private lemma expI_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : expI (∑ i ∈ s, f i) = ∏ i ∈ s, expI (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [expI]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, expI_add, ih]
private lemma addChar_star_eq_neg {G : Type} [AddCommGroup G] [Fintype G] (ψ : AddChar G ℂ) (x : G) : star (ψ x) = ψ (-x) := by
  have h1 : ψ x * ψ (-x) = 1 := (by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]); have h2 : ψ x * star (ψ x) = 1 := (by rw [Complex.star_def, Complex.mul_conj', AddChar.norm_apply]; norm_num)
  have hne : ψ x ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)
private lemma addChar_map_sum {G : Type} [AddCommGroup G] (ψ : AddChar G ℂ) {ι : Type*} (s : Finset ι) (g : ι → G) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]
private lemma card_sum_eq_fiber {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (x : Fin k → G) :
    ((Finset.univ.filter fun y : Fin k → G => ∑ i, x i = ∑ i, y i).card : ℝ) = (Fintype.card G : ℝ) ^ (k - 1) := by
  let i0 : Fin k := ⟨0, hk⟩
  let Rest := {i : Fin k // i ≠ i0}
  have hcard_rest : Fintype.card Rest = k - 1 := by
    have : Fintype.card Rest = (Finset.univ.erase i0).card := (by rw [Fintype.card_subtype]; congr 1; ext i; simp); rw [this, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hsum_erase_eq : ∀ (y : Fin k → G), ∑ j ∈ Finset.univ.erase i0, y j = ∑ r : Rest, y r.1 := fun y => by
    symm
    refine Finset.sum_bij (fun r _ => r.1) (fun r _ => Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  let e : {y : Fin k → G // ∑ i, x i = ∑ i, y i} ≃ (Rest → G) :=
    { toFun := fun y r => y.1 r.1
      invFun := fun f => ⟨fun i => if hi : i = i0 then (∑ j, x j) - ∑ r : Rest, f r else f ⟨i, hi⟩, by
          symm; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), dif_pos rfl, hsum_erase_eq]; have hrest : ∑ r : Rest, (if hr : r.1 = i0 then (∑ j, x j) - ∑ s : Rest, f s else f ⟨r.1, hr⟩) = ∑ r : Rest, f r := Finset.sum_congr rfl fun r _ => by rw [dif_neg r.2]
          rw [hrest, sub_add_cancel]⟩
      left_inv := fun ⟨y, hy⟩ => by
        ext i; by_cases hi : i = i0
        · subst hi; dsimp only; rw [dif_pos rfl, ← hsum_erase_eq y]
          have hsp := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i0); rw [← hy] at hsp; exact (eq_sub_of_add_eq hsp).symm
        · dsimp only; rw [dif_neg hi]
      right_inv := fun f => by ext ⟨i, hi⟩; dsimp only; rw [dif_neg hi] }
  have hcard : (Finset.univ.filter fun y : Fin k → G => ∑ i, x i = ∑ i, y i).card = Fintype.card G ^ (k - 1) := (by rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hcard_rest]); rw [hcard, Nat.cast_pow]
private lemma abs_sin_int_mul_le (m : ℤ) (u : ℝ) : |Real.sin ((m : ℝ) * u)| ≤ |(m : ℝ)| * |Real.sin u| := by
  have hnat : ∀ n : ℕ, |Real.sin ((n : ℝ) * u)| ≤ (n : ℝ) * |Real.sin u| := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]; have h1 : |Real.sin ((n : ℝ) * u) * Real.cos u| ≤ |Real.sin ((n : ℝ) * u)| := (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one u))
      have h2 : |Real.cos ((n : ℝ) * u) * Real.sin u| ≤ |Real.sin u| := (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)); linarith [abs_add_le (Real.sin ((n : ℝ) * u) * Real.cos u) (Real.cos ((n : ℝ) * u) * Real.sin u)]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hnat n
  · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact hnat n
private lemma sin_mul_sin_sub_mul_cos_nonneg {u : ℝ} (hu : |u| ≤ π) : 0 ≤ Real.sin u * (Real.sin u - u * Real.cos u) := by
  suffices hpos : ∀ v ∈ Set.Icc (0 : ℝ) π, 0 ≤ Real.sin v - v * Real.cos v by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hu1 : u ≤ π := by rwa [abs_of_nonneg hu0] at hu
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 hu1) (hpos u ⟨hu0, hu1⟩)
    · have hv0 : 0 ≤ -u := by linarith
      have hv1 : -u ≤ π := (by rw [abs_of_neg hu0] at hu; exact hu); have h1 := mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hv0 hv1) (hpos (-u) ⟨hv0, hv1⟩); simp only [Real.sin_neg, Real.cos_neg] at h1; linarith
  intro v hv
  let F : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hF0 : F 0 = 0 := (by simp [F]); have hcont : ContinuousOn F (Set.Icc 0 π) := (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn; have hmono : MonotoneOn F (Set.Icc 0 π) := monotoneOn_of_deriv_nonneg (convex_Icc 0 π) hcont
    (fun t _ => ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht; have hd : HasDerivAt F (t * Real.sin t) t := ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
      rw [hd.deriv]; exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le))
  have h := hmono ⟨le_rfl, Real.pi_pos.le⟩ hv hv.1; rwa [hF0] at h
private theorem thm2_tsallis_abelian (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    let N : ℝ := (Fintype.card G : ℝ); let D := AddChar G ℂ
    let f (g : G → ℂ) (ψ : D) : ℂ := (N : ℂ)⁻¹ * ∑ x : G, g x * star (ψ x)
    let T (k : ℕ) (g : G → ℂ) : ℝ := (1 - ∑ ψ : D, ‖f g ψ‖ ^ (2 * k)) / ((k : ℝ) - 1)
    (∀ k ≥ 2, ∀ φ ψ : G → ℝ, let v := expI ∘ φ; let w := expI ∘ ψ; T k v = 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2) ∧ (∀ m : ℤ, T k (v ^ m) ≤ (m : ℝ) ^ 2 * T k v) ∧ √(T k (v * w)) ≤ √(T k v) + √(T k w) ∧
      T k (v * w) + T k (v * star w) ≤ 2 * T k v + 2 * T k w) ∧
    ∀ φ : G → ℝ, (∀ x, 0 ≤ φ x ∧ φ x ≤ π) → deriv (fun s : ℝ => T 2 (fun x => expI (s * φ x))) 1 ≤ 2 * T 2 (fun x => expI (1 * φ x)) := by
  intro N D f T
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos; have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  have hid : ∀ k ≥ 2, ∀ φ : G → ℝ, T k (expI ∘ φ) = 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2) := fun k hk φ => by
    have hk1 : 1 ≤ k := (by omega)
    have hsum_norm : (∑ ψ : D, ‖f (expI ∘ φ) ψ‖ ^ (2 * k) : ℝ) = N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.cos (∑ i, (φ (x i) - φ (y i))) := by
      have hC : ((∑ ψ : D, ‖f (expI ∘ φ) ψ‖ ^ (2 * k) : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, expI (∑ i, (φ (x i) - φ (y i))) := by
        have hterm : ∀ ψ : D, ((‖f (expI ∘ φ) ψ‖ ^ (2 * k) : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ (2 * k) * ((∑ x : Fin k → G, ∏ i : Fin k, expI (φ (x i)) * ψ (-x i)) * (∑ y : Fin k → G, ∏ i : Fin k, star (expI (φ (y i))) * ψ (y i))) := fun ψ => by
          rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, mul_pow]
          have hf1 : f (expI ∘ φ) ψ = (N : ℂ)⁻¹ * ∑ x : G, expI (φ x) * ψ (-x) := (by dsimp [f]; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [← Complex.star_def, addChar_star_eq_neg])
          have hf2 : star (f (expI ∘ φ) ψ) = (N : ℂ)⁻¹ * ∑ y : G, star (expI (φ y)) * ψ y := (by rw [hf1, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum]; congr 1; exact Finset.sum_congr rfl fun y _ => by rw [star_mul', addChar_star_eq_neg, neg_neg])
          rw [hf2, hf1, mul_pow, mul_pow, Fintype.sum_pow, Fintype.sum_pow]; have hpow : ((N : ℂ)⁻¹) ^ k * ((N : ℂ)⁻¹) ^ k = ((N : ℂ)⁻¹) ^ (2 * k) := (by rw [← pow_add, two_mul])
          calc ((N : ℂ)⁻¹ ^ k * ∑ x : Fin k → G, ∏ i, expI (φ (x i)) * ψ (-x i)) * ((N : ℂ)⁻¹ ^ k * ∑ y : Fin k → G, ∏ i, star (expI (φ (y i))) * ψ (y i))
              = (((N : ℂ)⁻¹) ^ k * ((N : ℂ)⁻¹) ^ k) * ((∑ x : Fin k → G, ∏ i, expI (φ (x i)) * ψ (-x i)) * (∑ y : Fin k → G, ∏ i, star (expI (φ (y i))) * ψ (y i))) := by ring
            _ = _ := by rw [hpow]
        rw [Complex.ofReal_sum]; simp_rw [hterm]; rw [← Finset.mul_sum]
        have hexp : ∑ ψ : D, (∑ x : Fin k → G, ∏ i, expI (φ (x i)) * ψ (-x i)) * (∑ y : Fin k → G, ∏ i, star (expI (φ (y i))) * ψ (y i)) = ∑ x : Fin k → G, ∑ y : Fin k → G, expI (∑ i, (φ (x i) - φ (y i))) * ∑ ψ : D, ψ (∑ i, (y i - x i)) := by
          have hinner : ∀ ψ : D, (∑ x : Fin k → G, ∏ i, expI (φ (x i)) * ψ (-x i)) * (∑ y : Fin k → G, ∏ i, star (expI (φ (y i))) * ψ (y i)) = ∑ x : Fin k → G, ∑ y : Fin k → G, expI (∑ i, (φ (x i) - φ (y i))) * ψ (∑ i, (y i - x i)) := fun ψ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.prod_mul_distrib, expI_sum, addChar_map_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [sub_eq_add_neg, expI_add, expI_neg, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
          simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        rw [hexp]; have horth : ∀ x y : Fin k → G, ∑ ψ : D, ψ (∑ i, (y i - x i)) = if ∑ i, x i = ∑ i, y i then (N : ℂ) else 0 := fun x y => by rw [AddChar.sum_apply_eq_ite]; congr 1; simp only [Finset.sum_sub_distrib, sub_eq_zero, eq_comm]
        simp_rw [horth]
        have hpull : ∑ x : Fin k → G, ∑ y : Fin k → G, expI (∑ i, (φ (x i) - φ (y i))) * (if ∑ i, x i = ∑ i, y i then (N : ℂ) else 0) = (N : ℂ) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, expI (∑ i, (φ (x i) - φ (y i))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        rw [hpull, ← mul_assoc]; have h2k : 2 * k = (2 * k - 1) + 1 := (by omega)
        have hinv : ((N : ℂ)⁻¹) ^ (2 * k) * (N : ℂ) = ((N : ℂ)⁻¹) ^ (2 * k - 1) := by
          conv_lhs => rw [h2k, pow_succ]
          rw [mul_assoc, inv_mul_cancel₀ hN_ne, mul_one]
        rw [hinv]
      have hre := congrArg Complex.re hC; simp only [Complex.ofReal_re] at hre; rw [hre]; have hre_pow : ((((N : ℂ)⁻¹) ^ (2 * k - 1))).re = N⁻¹ ^ (2 * k - 1) := (by rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re])
      have him_pow : ((((N : ℂ)⁻¹) ^ (2 * k - 1))).im = 0 := (by rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_im]); rw [Complex.mul_re, hre_pow, him_pow, zero_mul, sub_zero, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun y _ => expI_re _
    have hcard_tot : N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ _y : Fin k → G with ∑ i, x i = ∑ i, _y i, (1 : ℝ) = 1 := by
      have h1 : ∀ x : Fin k → G, ∑ _y : Fin k → G with ∑ i, x i = ∑ i, _y i, (1 : ℝ) = N ^ (k - 1) := fun x => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact card_sum_eq_fiber hk1 x
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; have h2k : k + (k - 1) = 2 * k - 1 := (by omega); rw [← pow_add, h2k, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hN_pos.ne')]
    dsimp [T]; rw [hsum_norm]
    have hsub : 1 - N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.cos (∑ i, (φ (x i) - φ (y i))) = 2 * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2) := by
      conv_lhs => rw [← hcard_tot]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have htrig : ∀ θ : ℝ, 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := fun θ => by
        have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
        have hsq := Real.sin_sq_add_cos_sq (θ / 2); linarith
      have hsum : ∑ x : Fin k → G, ((∑ _y : Fin k → G with ∑ i, x i = ∑ i, _y i, (1 : ℝ)) - ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.cos (∑ i, (φ (x i) - φ (y i)))) = 2 * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => htrig _
      rw [hsum]; ring
    rw [hsub]; ring
  refine ⟨fun k hk φ ψ => ?_, fun φ hφ => ?_⟩
  · have hk_pos : 0 < (k : ℝ) - 1 := by have : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith
    have hc_pos : 0 ≤ 2 / ((k : ℝ) - 1) * N⁻¹ ^ (2 * k - 1) := (by positivity)
    refine ⟨hid k hk φ, fun m => ?_, ?_, ?_⟩
    · have hpow_eq : (expI ∘ φ) ^ m = expI ∘ (fun x => (m : ℝ) * φ x) := funext fun x => by change expI (φ x) ^ m = expI ((m : ℝ) * φ x); exact expI_zpow (φ x) m
      rw [hpow_eq, hid k hk (fun x => (m : ℝ) * φ x), hid k hk φ]
      have hfac : (m : ℝ) ^ 2 * (2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2)) = (2 / ((k : ℝ) - 1) * N⁻¹ ^ (2 * k - 1)) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, (m : ℝ) ^ 2 * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2 := by
        simp_rw [← Finset.mul_sum]; ring
      rw [hfac, ← mul_assoc]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) hc_pos
      have hlin : (∑ i, ((m : ℝ) * φ (x i) - (m : ℝ) * φ (y i))) / 2 = (m : ℝ) * ((∑ i, (φ (x i) - φ (y i))) / 2) := by
        have h1 : ∀ i, (m : ℝ) * φ (x i) - (m : ℝ) * φ (y i) = (m : ℝ) * (φ (x i) - φ (y i)) := fun _ => by ring
        simp_rw [h1, ← Finset.mul_sum]; ring
      rw [hlin]; have hab := abs_sin_int_mul_le m ((∑ i, (φ (x i) - φ (y i))) / 2); have hsq := mul_self_le_mul_self (abs_nonneg _) hab; rw [← sq, ← sq, sq_abs, mul_pow, sq_abs, sq_abs] at hsq; exact hsq
    · have hmul_eq : (expI ∘ φ) * (expI ∘ ψ) = expI ∘ (fun x => φ x + ψ x) := funext fun x => by change expI (φ x) * expI (ψ x) = expI (φ x + ψ x); exact (expI_add _ _).symm
      rw [hmul_eq, hid k hk (fun x => φ x + ψ x), hid k hk φ, hid k hk ψ]; set C := 2 / ((k : ℝ) - 1) * N⁻¹ ^ (2 * k - 1)
      let Δ1 (x y : Fin k → G) := (∑ i, (φ (x i) - φ (y i))) / 2
      let Δ2 (x y : Fin k → G) := (∑ i, (ψ (x i) - ψ (y i))) / 2
      set A := ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin (Δ1 x y) ^ 2; set B := ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin (Δ2 x y) ^ 2; have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hAB : ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2) ^ 2 ≤ (√A + √B) ^ 2 := by
        have htri : ∀ x y : Fin k → G, Real.sin ((∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2) ^ 2 ≤ (|Real.sin (Δ1 x y)| + |Real.sin (Δ2 x y)|) ^ 2 := fun x y => by
          have hadd : (∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2 = Δ1 x y + Δ2 x y := (by dsimp [Δ1, Δ2]; rw [← add_div, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
          rw [hadd, Real.sin_add]
          have h1 : |Real.sin (Δ1 x y) * Real.cos (Δ2 x y) + Real.cos (Δ1 x y) * Real.sin (Δ2 x y)| ≤ |Real.sin (Δ1 x y)| + |Real.sin (Δ2 x y)| := by
            have ha : |Real.sin (Δ1 x y) * Real.cos (Δ2 x y)| ≤ |Real.sin (Δ1 x y)| := (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            have hb : |Real.cos (Δ1 x y) * Real.sin (Δ2 x y)| ≤ |Real.sin (Δ2 x y)| := (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)); linarith [abs_add_le (Real.sin (Δ1 x y) * Real.cos (Δ2 x y)) (Real.cos (Δ1 x y) * Real.sin (Δ2 x y))]
          have hsq := mul_self_le_mul_self (abs_nonneg _) h1; rw [← sq, ← sq, sq_abs] at hsq; exact hsq
        refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => htri x y).trans ?_
        have hexp : ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, (|Real.sin (Δ1 x y)| + |Real.sin (Δ2 x y)|) ^ 2 = A + B + 2 * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, |Real.sin (Δ1 x y)| * |Real.sin (Δ2 x y)| := by
          have hpt : ∀ x y : Fin k → G, (|Real.sin (Δ1 x y)| + |Real.sin (Δ2 x y)|) ^ 2 = Real.sin (Δ1 x y) ^ 2 + Real.sin (Δ2 x y) ^ 2 + 2 * (|Real.sin (Δ1 x y)| * |Real.sin (Δ2 x y)|) := fun _ _ => by rw [add_sq, sq_abs, sq_abs]; ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
        rw [hexp, add_sq, sq_sqrt hA_nn, sq_sqrt hB_nn]
        have hcs : (∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, |Real.sin (Δ1 x y)| * |Real.sin (Δ2 x y)|) ^ 2 ≤ A * B := by
          let M := (Finset.univ : Finset ((Fin k → G) × (Fin k → G))).filter fun p => ∑ i, p.1 i = ∑ i, p.2 i
          have hrew : ∀ F : (Fin k → G) → (Fin k → G) → ℝ, ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, F x y = ∑ p ∈ M, F p.1 p.2 := fun F => by dsimp [M]; rw [Finset.sum_filter, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_filter]
          rw [hrew (fun x y => |Real.sin (Δ1 x y)| * |Real.sin (Δ2 x y)|)]; have hA' : A = ∑ p ∈ M, |Real.sin (Δ1 p.1 p.2)| ^ 2 := (by dsimp [A]; rw [hrew]; exact Finset.sum_congr rfl fun _ _ => (sq_abs _).symm)
          have hB' : B = ∑ p ∈ M, |Real.sin (Δ2 p.1 p.2)| ^ 2 := (by dsimp [B]; rw [hrew]; exact Finset.sum_congr rfl fun _ _ => (sq_abs _).symm); rw [hA', hB']; exact Finset.sum_mul_sq_le_sq_mul_sq M (fun p => |Real.sin (Δ1 p.1 p.2)|) (fun p => |Real.sin (Δ2 p.1 p.2)|)
        have hcs_sqrt : ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, |Real.sin (Δ1 x y)| * |Real.sin (Δ2 x y)| ≤ √A * √B := (by rw [← Real.sqrt_mul hA_nn]; exact Real.le_sqrt_of_sq_le hcs); linarith
      have hmulC : C * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2) ^ 2 ≤ (√(C * A) + √(C * B)) ^ 2 := by
        have hrhs : (√(C * A) + √(C * B)) ^ 2 = C * (√A + √B) ^ 2 := (by rw [Real.sqrt_mul hc_pos, Real.sqrt_mul hc_pos, ← mul_add, mul_pow, sq_sqrt hc_pos]); rw [hrhs]; exact mul_le_mul_of_nonneg_left hAB hc_pos
      have hrew1 : 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2) ^ 2) = C * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2) ^ 2 := (by dsimp [C]; ring)
      have hrew2 : 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * A) = C * A := (by dsimp [C]; ring); have hrew3 : 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * B) = C * B := (by dsimp [C]; ring); rw [hrew1, hrew2, hrew3]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hmulC⟩
    · have hmul1 : (expI ∘ φ) * (expI ∘ ψ) = expI ∘ (fun x => φ x + ψ x) := funext fun x => (expI_add _ _).symm
      have hmul2 : (expI ∘ φ) * star (expI ∘ ψ) = expI ∘ (fun x => φ x - ψ x) := funext fun x => by change expI (φ x) * star (expI (ψ x)) = expI (φ x - ψ x); rw [← expI_neg, ← expI_add, sub_eq_add_neg]
      rw [hmul1, hmul2, hid k hk (fun x => φ x + ψ x), hid k hk (fun x => φ x - ψ x), hid k hk φ, hid k hk ψ]
      have hpt : ∀ a b : ℝ, Real.sin ((a + b) / 2) ^ 2 + Real.sin ((a - b) / 2) ^ 2 ≤ 2 * Real.sin (a / 2) ^ 2 + 2 * Real.sin (b / 2) ^ 2 := fun a b => by
        have hsin : ∀ θ : ℝ, 2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ := fun θ => by
          have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have h1 := hsin (a + b); have h2 := hsin (a - b); have h3 := hsin a; have h4 := hsin b; have hca := Real.cos_add a b; have hcs := Real.cos_sub a b; have h1a : 0 ≤ 1 - Real.cos a := (by linarith [Real.cos_le_one a])
        have h1b : 0 ≤ 1 - Real.cos b := (by linarith [Real.cos_le_one b]); nlinarith [mul_nonneg h1a h1b]
      set C := 2 / ((k : ℝ) - 1) * N⁻¹ ^ (2 * k - 1)
      have hL : 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) + ψ (x i) - (φ (y i) + ψ (y i)))) / 2) ^ 2) + 2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - ψ (x i) - (φ (y i) - ψ (y i)))) / 2) ^ 2) =
          C * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, (Real.sin (((∑ i, (φ (x i) - φ (y i))) + (∑ i, (ψ (x i) - ψ (y i)))) / 2) ^ 2 + Real.sin (((∑ i, (φ (x i) - φ (y i))) - (∑ i, (ψ (x i) - ψ (y i)))) / 2) ^ 2) := by
        dsimp [C]; rw [← mul_assoc, ← mul_assoc, ← mul_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; congr 2 <;> congr 1 <;> congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      have hR : 2 * (2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2)) + 2 * (2 / ((k : ℝ) - 1) * (N⁻¹ ^ (2 * k - 1) * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (ψ (x i) - ψ (y i))) / 2) ^ 2)) =
          C * ∑ x : Fin k → G, ∑ y : Fin k → G with ∑ i, x i = ∑ i, y i, (2 * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2 + 2 * Real.sin ((∑ i, (ψ (x i) - ψ (y i))) / 2) ^ 2) := by
        dsimp [C]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hL, hR]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt _ _) hc_pos
  · -- Universal Semicircle Phase-Flow at k = 2
    have hfun : (fun s : ℝ => T 2 (fun x => expI (s * φ x))) = fun s : ℝ => 2 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin (s * ((∑ i, (φ (x i) - φ (y i))) / 2)) ^ 2 := funext fun s => by
      have h := hid 2 (by norm_num) (fun x => s * φ x); change T 2 (expI ∘ fun x => s * φ x) = _; rw [h]; rw [show (2 : ℝ) / ((2 : ℕ) - 1) = 2 by norm_num, show 2 * 2 - 1 = 3 by norm_num, ← mul_assoc]; congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hlin : (∑ i : Fin 2, (s * φ (x i) - s * φ (y i))) / 2 = s * ((∑ i : Fin 2, (φ (x i) - φ (y i))) / 2) := by
        have h1 : ∀ i : Fin 2, s * φ (x i) - s * φ (y i) = s * (φ (x i) - φ (y i)) := fun _ => by ring
        simp_rw [h1, ← Finset.mul_sum]; ring
      rw [hlin]
    have hd : HasDerivAt (fun s : ℝ => T 2 (fun x => expI (s * φ x)))
        (2 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, 2 * ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2)) 1 := by
      rw [hfun]
      refine (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_).const_mul (2 * N⁻¹ ^ 3)
      set u := (∑ i : Fin 2, (φ (x i) - φ (y i))) / 2; have h1 : HasDerivAt (fun s : ℝ => s * u) u 1 := (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const u); have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * u)) (Real.cos (1 * u) * u) 1 := h1.sin
      exact (h2.pow 2).congr_deriv (by rw [one_mul]; ring)
    rw [hd.deriv, show T 2 (fun x => expI (1 * φ x)) = 2 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2 by rw [congrFun hfun 1]; simp_rw [one_mul]]
    have hdiff : 2 * (2 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2) - 2 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, 2 * ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2) =
        4 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * (Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) - ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2)) := by
      have h2 : ∀ x y : Fin 2 → G, 2 * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2 - 2 * ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2) =
          2 * (Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * (Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) - ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2))) := fun _ _ => by ring
      have hsub : 2 * (∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) ^ 2) - ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, 2 * ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2) =
          2 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * (Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) - ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => h2 x y
      linarith [congrArg (fun z => 2 * N⁻¹ ^ 3 * z) hsub]
    suffices hnn : 0 ≤ 4 * N⁻¹ ^ 3 * ∑ x : Fin 2 → G, ∑ y : Fin 2 → G with ∑ i, x i = ∑ i, y i, Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) * (Real.sin ((∑ i, (φ (x i) - φ (y i))) / 2) - ((∑ i, (φ (x i) - φ (y i))) / 2) * Real.cos ((∑ i, (φ (x i) - φ (y i))) / 2)) by linarith
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
    refine sin_mul_sin_sub_mul_cos_nonneg ?_
    rw [Fin.sum_univ_two, abs_le]; have h0 := hφ (x 0); have h1 := hφ (x 1); have h2 := hφ (y 0); have h3 := hφ (y 1)
    constructor <;> linarith
/-! ### Part 3: Theorem 3 (`P68-2B` — Purely Analytic Universal `p_0'(1) ≤ 2 p_0(1)` & Complete `H_{Ω_2}'(1) ≤ 2 H_{Ω_2}(1)`) -/
private noncomputable def Dfn (δ : ℝ) : ℝ := 1 - Real.cos δ - (δ / 2) * Real.sin δ
private lemma Dfn_even (δ : ℝ) : Dfn (-δ) = Dfn δ := by unfold Dfn; simp; ring
private lemma Dfn_zero : Dfn 0 = 0 := by simp [Dfn]
private lemma Dfn_pi : Dfn π = 2 := by unfold Dfn; simp; ring
private lemma hasDerivAt_Dfn (δ : ℝ) : HasDerivAt Dfn ((Real.sin δ - δ * Real.cos δ) / 2) δ := by
  have h1 : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin δ) δ := ((hasDerivAt_const δ (1 : ℝ)).fun_sub (Real.hasDerivAt_cos δ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x => (x / 2) * Real.sin x) ((1 / 2) * Real.sin δ + (δ / 2) * Real.cos δ) δ := (((hasDerivAt_id' δ).div_const 2).fun_mul (Real.hasDerivAt_sin δ)).congr_deriv (by ring); exact (h1.fun_sub h2).congr_deriv (by ring)
private lemma Dfn_monoOn : MonotoneOn Dfn (Set.Icc 0 π) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 π) ?_ (fun x _ => (hasDerivAt_Dfn x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  · exact ((continuous_const.sub Real.continuous_cos).sub ((continuous_id.div_const 2).mul Real.continuous_sin)).continuousOn
  · rw [interior_Icc] at hx; rw [(hasDerivAt_Dfn x).deriv]
    have hpos : 0 ≤ Real.sin x - x * Real.cos x := by
      let F : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
      have hmono : MonotoneOn F (Set.Icc 0 π) := monotoneOn_of_deriv_nonneg (convex_Icc 0 π)
        (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
        (fun t _ => ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; have hd : HasDerivAt F (t * Real.sin t) t := ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv (by ring)
          rw [hd.deriv]; exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le))
      have h := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le; simpa [F] using h
    linarith
private lemma Dfn_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π) : 0 ≤ Dfn δ := by rw [← Dfn_zero]; exact Dfn_monoOn ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, h1⟩ h0
private lemma Dfn_convexOn : ConvexOn ℝ (Set.Icc 0 π) Dfn := by
  have hd_eq : deriv Dfn = fun x => (Real.sin x - x * Real.cos x) / 2 := funext fun x => (hasDerivAt_Dfn x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv Dfn) (x * Real.sin x / 2) x := fun x => by rw [hd_eq]; exact (((Real.hasDerivAt_sin x).fun_sub ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x))).div_const 2).congr_deriv (by ring)
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 π) ?_ (fun x _ => (hasDerivAt_Dfn x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hd2 x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  · exact ((continuous_const.sub Real.continuous_cos).sub ((continuous_id.div_const 2).mul Real.continuous_sin)).continuousOn
  · rw [interior_Icc] at hx; change 0 ≤ deriv (deriv Dfn) x; rw [(hd2 x).deriv]
    exact div_nonneg (mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le)) (by norm_num)
private lemma Dfn_le_linear {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π) : Dfn δ ≤ (2 / π) * δ := by
  have hpi : 0 < π := Real.pi_pos; have ha : 0 ≤ 1 - δ / π := (by rw [sub_nonneg, div_le_one hpi]; exact h1); have hb : 0 ≤ δ / π := div_nonneg h0 hpi.le; have hab : (1 - δ / π) + δ / π = 1 := (by ring)
  have hcomb : (1 - δ / π) • (0 : ℝ) + (δ / π) • π = δ := (by simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hpi.ne']); have hcv := Dfn_convexOn.2 ⟨le_rfl, hpi.le⟩ ⟨hpi.le, le_rfl⟩ ha hb hab
  rw [hcomb, Dfn_zero, Dfn_pi] at hcv; simp only [smul_eq_mul, mul_zero, zero_add] at hcv; linarith [show δ / π * 2 = 2 / π * δ by ring]
private lemma Dfn_supermod {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hsum : x + y + z ≤ π) : Dfn (x + y) + Dfn (y + z) ≤ Dfn y + Dfn (x + y + z) := by
  by_cases hxz : x + z = 0
  · have hx0 : x = 0 := by linarith
    have hz0 : z = 0 := (by linarith); simp [hx0, hz0]
  · have hpos : 0 < x + z := lt_of_le_of_ne (by linarith) (Ne.symm hxz)
    let t := x / (x + z)
    have ht0 : 0 ≤ t := div_nonneg hx hpos.le; have ht1 : 0 ≤ 1 - t := (by dsimp [t]; rw [sub_nonneg, div_le_one hpos]; linarith); have h1 : (1 - t) • y + t • (x + y + z) = x + y := (by dsimp [t]; field_simp [hpos.ne']; ring)
    have h2 : t • y + (1 - t) • (x + y + z) = y + z := (by dsimp [t]; field_simp [hpos.ne']; ring); have hc1 := Dfn_convexOn.2 ⟨hy, by linarith⟩ ⟨by linarith, hsum⟩ ht1 ht0 (by ring)
    have hc2 := Dfn_convexOn.2 ⟨hy, by linarith⟩ ⟨by linarith, hsum⟩ ht0 ht1 (by ring)
    rw [h1] at hc1; rw [h2] at hc2; simp only [smul_eq_mul] at hc1 hc2; linarith
private theorem thm3_p0_flow (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (φ : G → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) :
    let N : ℝ := (Fintype.card G : ℝ)
    let f (g : G → ℂ) (ψ : AddChar G ℂ) : ℂ := (N : ℂ)⁻¹ * ∑ x : G, g x * star (ψ x)
    let g (s : ℝ) (x : G) : ℂ := expI (s * φ x)
    deriv (fun s : ℝ => ‖f (g s) 0‖ ^ 2) 1 ≤ 2 * ‖f (g 1) 0‖ ^ 2 := by
  intro N f g
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hp0_eq : ∀ s : ℝ, ‖f (g s) 0‖ ^ 2 = N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Real.cos (s * (φ x - φ y)) := fun s => by
    have hC : ((‖f (g s) 0‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ 2 * ∑ x : G, ∑ y : G, expI (s * (φ x - φ y)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; have hf1 : f (g s) 0 = (N : ℂ)⁻¹ * ∑ x : G, expI (s * φ x) := (by dsimp [f, g]; simp)
      have hf2 : star (f (g s) 0) = (N : ℂ)⁻¹ * ∑ y : G, star (expI (s * φ y)) := (by rw [hf1, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum]); rw [hf2, hf1]
      have hmul : ((N : ℂ)⁻¹ * ∑ x : G, expI (s * φ x)) * ((N : ℂ)⁻¹ * ∑ y : G, star (expI (s * φ y))) = ((N : ℂ)⁻¹) ^ 2 * ∑ x : G, ∑ y : G, expI (s * φ x) * star (expI (s * φ y)) := by
        rw [sq]; calc _ = ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ((∑ x : G, expI (s * φ x)) * (∑ y : G, star (expI (s * φ y)))) := by ring
          _ = _ := by congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      rw [hmul]; congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [← expI_neg, ← expI_add]; congr 1; ring
    have hre := congrArg Complex.re hC; simp only [Complex.ofReal_re] at hre; rw [hre]; have hre_p : ((((N : ℂ)⁻¹) ^ 2)).re = N⁻¹ ^ 2 := (by rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_re])
    have him_p : ((((N : ℂ)⁻¹) ^ 2)).im = 0 := (by rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.ofReal_im]); rw [Complex.mul_re, hre_p, him_p, zero_mul, sub_zero, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun y _ => expI_re _
  have hd : HasDerivAt (fun s : ℝ => ‖f (g s) 0‖ ^ 2)
      (N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, -((φ x - φ y) * Real.sin (φ x - φ y))) 1 := by
    have hfn : (fun s : ℝ => ‖f (g s) 0‖ ^ 2) = fun s => N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Real.cos (s * (φ x - φ y)) := funext hp0_eq; rw [hfn]; refine (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_).const_mul (N⁻¹ ^ 2)
    have h1 : HasDerivAt (fun s : ℝ => s * (φ x - φ y)) (φ x - φ y) 1 := (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const (φ x - φ y)); exact h1.cos.congr_deriv (by rw [one_mul]; ring)
  rw [hd.deriv, hp0_eq 1]; simp_rw [one_mul]; have h1sum : N⁻¹ ^ 2 * ∑ _x : G, ∑ _y : G, (1 : ℝ) = 1 := (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; change N⁻¹ ^ 2 * (N * N) = 1; rw [← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne')])
  have hrew : 2 * (N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Real.cos (φ x - φ y)) - N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, -((φ x - φ y) * Real.sin (φ x - φ y)) = 2 - 2 * (N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Dfn |φ x - φ y|) := by
    have hD : ∀ x y : G, 2 * Real.cos (φ x - φ y) + (φ x - φ y) * Real.sin (φ x - φ y) = 2 - 2 * Dfn |φ x - φ y| := fun x y => by
      have hev : Dfn |φ x - φ y| = Dfn (φ x - φ y) := by
        rcases le_or_gt 0 (φ x - φ y) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Dfn_even]
      rw [hev]; unfold Dfn; ring
    have hsum : 2 * (∑ x : G, ∑ y : G, Real.cos (φ x - φ y)) - ∑ x : G, ∑ y : G, -((φ x - φ y) * Real.sin (φ x - φ y)) = 2 * (∑ _x : G, ∑ _y : G, (1 : ℝ)) - 2 * ∑ x : G, ∑ y : G, Dfn |φ x - φ y| := by
      conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      conv_rhs => arg 1; rw [Finset.mul_sum]
      conv_rhs => arg 2; rw [Finset.mul_sum]
      conv_rhs => rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      conv_rhs => arg 1; rw [Finset.mul_sum]
      conv_rhs => arg 2; rw [Finset.mul_sum]
      conv_rhs => rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by linarith [hD x y]
    have hmul := congrArg (fun z => N⁻¹ ^ 2 * z) hsum; rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc] at hmul; linarith
  suffices hD_le : N⁻¹ ^ 2 * ∑ x : G, ∑ y : G, Dfn |φ x - φ y| ≤ 1 by linarith
  have hpi_pos : 0 < π := Real.pi_pos
  let α : G → ℝ := fun x => φ x / π
  have hα : ∀ x, 0 ≤ α x ∧ α x ≤ 1 := fun x => ⟨div_nonneg (hφ x).1 hpi_pos.le, (div_le_one hpi_pos).mpr (hφ x).2⟩
  have hpt : ∀ x y : G, Dfn |φ x - φ y| ≤ 2 * (α x * (1 - α y) + (1 - α x) * α y) := fun x y => by
    have hab_le : |φ x - φ y| ≤ π := abs_le.mpr ⟨by linarith [(hφ x).1, (hφ y).2], by linarith [(hφ x).2, (hφ y).1]⟩
    have h1 := Dfn_le_linear (abs_nonneg _) hab_le; have h2 : (2 / π) * |φ x - φ y| = 2 * |α x - α y| := (by dsimp [α]; rw [← sub_div, abs_div, abs_of_pos hpi_pos]; field_simp [hpi_pos.ne'])
    have h3 : |α x - α y| ≤ α x * (1 - α y) + (1 - α x) * α y := abs_le.mpr ⟨by nlinarith [(hα x).1, (hα x).2, (hα y).1, (hα y).2], by nlinarith [(hα x).1, (hα x).2, (hα y).1, (hα y).2]⟩
    linarith
  have hsum_le : ∑ x : G, ∑ y : G, Dfn |φ x - φ y| ≤ N ^ 2 := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y).trans ?_
    set S := ∑ x : G, α x; have hcompl : ∑ y : G, (1 - α y) = N - S := (by rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
    have hinner : ∀ x : G, ∑ y : G, 2 * (α x * (1 - α y) + (1 - α x) * α y) = 2 * (α x * (N - S) + (1 - α x) * S) := fun x => by rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcompl]
    have heval : ∑ x : G, ∑ y : G, 2 * (α x * (1 - α y) + (1 - α x) * α y) = 4 * S * (N - S) := (by simp_rw [hinner]; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hcompl]; ring); rw [heval]; nlinarith [sq_nonneg (2 * S - N)]
  have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ N⁻¹ ^ 2); rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hN_pos.ne'), ← inv_pow] at hm; exact hm
private lemma hasDerivAt_negMulLog_norm_sq {z : ℝ → ℂ} {z' : ℂ} {p' : ℝ}
    (hz : HasDerivAt z z' 1) (hp' : HasDerivAt (fun t => ‖z t‖ ^ 2) p' 1) :
    HasDerivAt (fun t => negMulLog (‖z t‖ ^ 2)) (-(p' * (log (‖z 1‖ ^ 2) + 1))) 1 := by
  by_cases hz0 : z 1 = 0
  · have hp0 : ‖z 1‖ ^ 2 = 0 := by simp [hz0]
    have hp'_eq : p' = 0 := by
      have hmin : IsLocalMin (fun t => ‖z t‖ ^ 2) 1 := Filter.Eventually.of_forall fun t => by change ‖z 1‖ ^ 2 ≤ ‖z t‖ ^ 2; rw [hp0]; positivity
      exact hmin.hasDerivAt_eq_zero hp'
    rw [hp'_eq, zero_mul, neg_zero]; rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hbigO : (fun h : ℝ => z (1 + h)) =O[nhds 0] (fun h : ℝ => h) := by
      have h1 := hz.isBigO_sub; rw [hz0] at h1; simp only [sub_zero] at h1; have htend : Filter.Tendsto (fun h : ℝ => 1 + h) (nhds 0) (nhds 1) := (by have hc : ContinuousAt (fun h : ℝ => (1 : ℝ) + h) 0 := (continuous_const.add continuous_id).continuousAt; simpa using hc.tendsto)
      have hcomp := h1.comp_tendsto htend; simpa [Function.comp_def, add_sub_cancel_left] using hcomp
    obtain ⟨C, hC_ev⟩ := hbigO.bound; have hC0 : 0 ≤ max C 1 := (by positivity); set M := max C 1; have hM_pos : 0 < M := (by positivity); rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hsmall : ∀ᶠ h : ℝ in nhds 0, |h| ≤ min (1 / M ^ 2) ((ε / (4 * M ^ 2)) ^ 2) := by
      have hmin_pos : 0 < min (1 / M ^ 2) ((ε / (4 * M ^ 2)) ^ 2) := lt_min (by positivity) (by positivity); exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 hmin_pos) fun h hh => by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh; exact hh.le
    filter_upwards [hC_ev, hsmall] with h hCh hsm
    rw [hp0, negMulLog_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]; have hzh : ‖z (1 + h)‖ ≤ M * |h| := (by have h1 : ‖z (1 + h)‖ ≤ C * ‖h‖ := hCh; rw [Real.norm_eq_abs] at h1; exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    set u := ‖z (1 + h)‖ ^ 2; have hu0 : 0 ≤ u := sq_nonneg _; have hu_le : u ≤ M ^ 2 * |h| ^ 2 := (by dsimp [u]; rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hzh 2)
    have hMh_le1 : M * |h| ≤ 1 := by
      have h1 : |h| ≤ 1 / M ^ 2 := hsm.trans (min_le_left _ _); have hM1 : 1 ≤ M := le_max_right _ _; have : M * |h| ≤ M * (1 / M ^ 2) := mul_le_mul_of_nonneg_left h1 hM_pos.le; have hinv : M * (1 / M ^ 2) = 1 / M := (by field_simp [hM_pos.ne'])
      have h1M : 1 / M ≤ 1 := (div_le_one hM_pos).mpr hM1; linarith
    have hu1 : u ≤ 1 := hu_le.trans (by rw [← mul_pow]; nlinarith [mul_nonneg hM_pos.le (abs_nonneg h)])
    have hnml_nn : 0 ≤ negMulLog u := by
      rcases hu0.eq_or_lt with h0 | hup
      · rw [← h0, negMulLog_zero]
      · unfold negMulLog; rw [neg_mul]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hup.le (log_nonpos hup.le hu1))
    simp only [smul_zero, sub_zero]; rw [abs_of_nonneg hnml_nn]
    rcases hu0.eq_or_lt with h0 | hup
    · rw [← h0, negMulLog_zero]; positivity
    · set s := √(√u)
      have hs_pos : 0 < s := sqrt_pos.mpr (sqrt_pos.mpr hup); have hs4 : s ^ 4 = u := (by dsimp [s]; rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (sqrt_nonneg u), sq_sqrt hu0])
      have hlog_u : -log u ≤ 4 / s := (by have h1 := log_le_sub_one_of_pos (one_div_pos.mpr hs_pos); rw [one_div, log_inv] at h1; have h2 : log u = 4 * log s := (by rw [← hs4, log_pow]; norm_num); rw [div_eq_mul_inv]; linarith)
      have hnml_le : negMulLog u ≤ 4 * s ^ 3 := (by unfold negMulLog; have hm := mul_le_mul_of_nonneg_left hlog_u hup.le; have hsimp : u * (4 / s) = 4 * s ^ 3 := (by rw [← hs4]; field_simp [hs_pos.ne']); linarith)
      have hs_le : s ≤ √(M * |h|) := by
        dsimp [s]; refine sqrt_le_sqrt ?_
        rw [← sqrt_sq (by positivity : 0 ≤ M * |h|)]; exact sqrt_le_sqrt (by rw [mul_pow]; exact hu_le)
      have hs3_le : s ^ 3 ≤ (M * |h|) * √(M * |h|) := by
        calc s ^ 3 ≤ √(M * |h|) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
          _ = √(M * |h|) ^ 2 * √(M * |h|) := by ring
          _ = (M * |h|) * √(M * |h|) := by rw [sq_sqrt (by positivity)]
      have hsqrt_le : √(M * |h|) ≤ ε / (4 * M) := by
        have h2 : |h| ≤ (ε / (4 * M ^ 2)) ^ 2 := hsm.trans (min_le_right _ _); have hM1 : 1 ≤ M := le_max_right _ _
        have h3 : M * |h| ≤ (ε / (4 * M)) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left h2 hM_pos.le
          have hcomp : M * (ε / (4 * M ^ 2)) ^ 2 ≤ (ε / (4 * M)) ^ 2 := (by have heq : M * (ε / (4 * M ^ 2)) ^ 2 = (1 / M) * (ε / (4 * M)) ^ 2 := (by field_simp [hM_pos.ne']); rw [heq]; exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hM_pos).mpr hM1)); linarith
        rw [← sqrt_sq (by positivity : 0 ≤ ε / (4 * M))]; exact sqrt_le_sqrt h3
      calc negMulLog u ≤ 4 * ((M * |h|) * √(M * |h|)) := by linarith
        _ ≤ 4 * ((M * |h|) * (ε / (4 * M))) := by gcongr
        _ = ε * |h| := by field_simp [hM_pos.ne']
  · have hp_pos : 0 < ‖z 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hfn : (fun t => negMulLog (‖z t‖ ^ 2)) = fun t => -(‖z t‖ ^ 2 * log (‖z t‖ ^ 2)) := funext fun _ => by unfold negMulLog; ring
    rw [hfn]; exact (hp'.fun_mul (hp'.log hp_pos.ne')).neg.congr_deriv (by field_simp [hp_pos.ne'])
private lemma sin_cot_antitone_pair {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π / 2) : v * Real.sin u * Real.cos v ≤ u * Real.cos u * Real.sin v := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · simp
  · have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos]); have hsv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv_pos (by linarith [Real.pi_pos])
    let F : ℝ → ℝ := fun w => w * Real.cos w / Real.sin w
    have hanti : AntitoneOn F (Set.Icc u v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u v) ?_ ?_ ?_
      · exact (continuousOn_id.mul Real.continuous_cos.continuousOn).div Real.continuous_sin.continuousOn fun w hw => (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hu_pos hw.1) (by linarith [hw.2, Real.pi_pos])).ne'
      · intro w hw; rw [interior_Icc] at hw
        have hsw : Real.sin w ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (lt_trans hu_pos hw.1) (by linarith [hw.2, Real.pi_pos])).ne'; exact (((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w)).fun_div (Real.hasDerivAt_sin w) hsw).differentiableAt.differentiableWithinAt
      · intro w hw; rw [interior_Icc] at hw
        have hsw_pos : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi (lt_trans hu_pos hw.1) (by linarith [hw.2, Real.pi_pos])
        have hd : HasDerivAt F ((Real.sin w * Real.cos w - w) / Real.sin w ^ 2) w := by
          refine (((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w)).fun_div (Real.hasDerivAt_sin w) hsw_pos.ne').congr_deriv ?_
          have hsq := Real.sin_sq_add_cos_sq w; field_simp [hsw_pos.ne']; linear_combination -w * hsq
        rw [hd.deriv]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _); have hsin2 : Real.sin (2 * w) ≤ 2 * w := Real.sin_le (by linarith [hu_pos, hw.1]); rw [Real.sin_two_mul] at hsin2; linarith
    have hle := hanti ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv; dsimp [F] at hle; rw [div_le_div_iff₀ hsv hsu] at hle; linarith
private lemma two_sin_sub_cos_monoOn : MonotoneOn (fun w : ℝ => 2 * Real.sin w - w * Real.cos w) (Set.Icc 0 (π / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    ((continuous_const.mul Real.continuous_sin).sub (continuous_id.mul Real.continuous_cos)).continuousOn
    (fun w _ => (((Real.hasDerivAt_sin w).const_mul 2).fun_sub ((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w))).differentiableAt.differentiableWithinAt)
    fun w hw => ?_
  rw [interior_Icc] at hw; have hd : HasDerivAt (fun x => 2 * Real.sin x - x * Real.cos x) (Real.cos w + w * Real.sin w) w := (((Real.hasDerivAt_sin w).const_mul 2).fun_sub ((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w))).congr_deriv (by ring); rw [hd.deriv]
  exact add_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hw.1, Real.pi_pos], hw.2.le⟩)
    (mul_nonneg hw.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1.le (by linarith [hw.2, Real.pi_pos])))
private lemma mul_cos_le_sin {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ π / 2) : w * Real.cos w ≤ Real.sin w := by
  have h := sin_mul_sin_sub_mul_cos_nonneg (u := w) (by rw [abs_of_nonneg hw0]; linarith [Real.pi_pos])
  rcases hw0.eq_or_lt with rfl | hw_pos
  · simp
  · have hsp : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi hw_pos (by linarith [Real.pi_pos])
    nlinarith
private lemma hd_cos_mul (d : ℝ) : HasDerivAt (fun s : ℝ => Real.cos (s * d)) (-d * Real.sin d) 1 := by have h1 : HasDerivAt (fun s : ℝ => s * d) d 1 := (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const d); exact h1.cos.congr_deriv (by rw [one_mul]; ring)
private lemma hd_sin_mul (d : ℝ) : HasDerivAt (fun s : ℝ => Real.sin (s * d)) (d * Real.cos d) 1 := by have h1 : HasDerivAt (fun s : ℝ => s * d) d 1 := (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const d); exact h1.sin.congr_deriv (by rw [one_mul]; ring)
private lemma localMin_zero_deriv {p : ℝ → ℝ} {dp : ℝ} (hp : ∀ t, 0 ≤ p t) (hdp : HasDerivAt p dp 1) (h0 : p 1 = 0) : dp = 0 := by
  have hmin : IsLocalMin p 1 := Filter.Eventually.of_forall fun t => by rw [h0]; exact hp t
  exact hmin.hasDerivAt_eq_zero hdp
private lemma omega2_case_ge {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha_pi : a ≤ π) (hb_pi : b ≤ π)
    (hc_ge : π / 2 ≤ c) (hc_pi : c ≤ π)
    {p00 p10 p01 p11 : ℝ → ℝ} {d00 d10 d01 d11 : ℝ}
    (hp00_nn : ∀ t, 0 ≤ p00 t) (hp10_nn : ∀ t, 0 ≤ p10 t) (hp01_nn : ∀ t, 0 ≤ p01 t) (hp11_nn : ∀ t, 0 ≤ p11 t)
    (hdp00 : HasDerivAt p00 d00 1) (hdp10 : HasDerivAt p10 d10 1) (hdp01 : HasDerivAt p01 d01 1) (hdp11 : HasDerivAt p11 d11 1)
    (hp00_abc : ∀ s, 4 * p00 s = Real.cos (s * a / 2) ^ 2 + Real.cos (s * b / 2) ^ 2 + 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c))
    (hp10_abc : ∀ s, 4 * p10 s = Real.cos (s * a / 2) ^ 2 + Real.cos (s * b / 2) ^ 2 - 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c))
    (hp01_abc : ∀ s, 4 * p01 s = Real.sin (s * a / 2) ^ 2 + Real.sin (s * b / 2) ^ 2 + 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c))
    (hp11_abc : ∀ s, 4 * p11 s = Real.sin (s * a / 2) ^ 2 + Real.sin (s * b / 2) ^ 2 - 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c))
    (hsum_p : p00 1 + p10 1 + p01 1 + p11 1 = 1) (hd_sum : d00 + d10 + d01 + d11 = 0)
    (hdY_eq : d01 + d11 = (a * Real.sin a + b * Real.sin b) / 4)
    (ha00_nn : 0 ≤ 2 * p00 1 - d00) :
    0 ≤ (2 * p00 1 - d00) * (-log (p00 1)) + (2 * p10 1 - d10) * (-log (p10 1)) + (2 * p01 1 - d01) * (-log (p01 1)) + (2 * p11 1 - d11) * (-log (p11 1)) := by
  set a00 := 2 * p00 1 - d00; set a10 := 2 * p10 1 - d10; set a01 := 2 * p01 1 - d01; set a11 := 2 * p11 1 - d11; set M := p00 1 + p10 1; set Y := p01 1 + p11 1; set dM := d00 + d10; set dY := d01 + d11
  have hsin_sq : ∀ θ : ℝ, Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := fun θ => by have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hMY : M + Y = 1 := (by dsimp [M, Y]; linarith only [hsum_p]); have hY_abc : Y = (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2) / 2 := (by have h1 := hp01_abc 1; have h2 := hp11_abc 1; simp only [one_mul] at h1 h2; dsimp [Y]; linarith only [h1, h2])
  have hdM_eq : dM = -dY := (by dsimp [dM, dY]; linarith only [hd_sum]); have h2Y_sub : 2 * Y - dY = (Dfn a + Dfn b) / 2 := (by rw [hY_abc, hsin_sq a, hsin_sq b, hdY_eq]; unfold Dfn; ring)
  have h2Y_nn : 0 ≤ 2 * Y - dY := (by rw [h2Y_sub]; exact div_nonneg (add_nonneg (Dfn_nonneg ha0 ha_pi) (Dfn_nonneg hb0 hb_pi)) (by norm_num))
  have hdY_nn : 0 ≤ dY := (by rw [hdY_eq]; exact div_nonneg (add_nonneg (mul_nonneg ha0 (Real.sin_nonneg_of_nonneg_of_le_pi ha0 ha_pi)) (mul_nonneg hb0 (Real.sin_nonneg_of_nonneg_of_le_pi hb0 hb_pi))) (by norm_num))
  have h2M_nn : 0 ≤ 2 * M - dM := (by rw [hdM_eq]; dsimp [M]; linarith only [hp00_nn 1, hp10_nn 1, hdY_nn]); have hcos_c_np : Real.cos c ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hc_ge (by linarith only [hc_pi, Real.pi_pos])
  have ha_half : 0 ≤ a / 2 ∧ a / 2 ≤ π / 2 := ⟨by linarith only [ha0], by linarith only [ha_pi]⟩
  have hb_half : 0 ≤ b / 2 ∧ b / 2 ≤ π / 2 := ⟨by linarith only [hb0], by linarith only [hb_pi]⟩
  have hcos_a_nn : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha_half.1, Real.pi_pos], ha_half.2⟩; have hcos_b_nn : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hb_half.1, Real.pi_pos], hb_half.2⟩
  have hsin_a_nn : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi ha_half.1 (by linarith only [ha_half.2, Real.pi_pos]); have hsin_b_nn : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hb_half.1 (by linarith only [hb_half.2, Real.pi_pos])
  have hP1 : 0 ≤ (2 * M - dM) * (-log M) + (2 * Y - dY) * (-log Y) := by
    have hM0 : 0 ≤ M := add_nonneg (hp00_nn 1) (hp10_nn 1); have hY0 : 0 ≤ Y := add_nonneg (hp01_nn 1) (hp11_nn 1); exact add_nonneg (mul_nonneg h2M_nn (neg_nonneg.mpr (log_nonpos hM0 (by linarith only [hMY, hY0]))))
      (mul_nonneg h2Y_nn (neg_nonneg.mpr (log_nonpos hY0 (by linarith only [hMY, hM0]))))
  have hP2 : 0 ≤ a00 * (-log (p00 1)) + a10 * (-log (p10 1)) - (2 * M - dM) * (-log M) := by
    have hp00_le_10 : p00 1 ≤ p10 1 := (by have h1 := hp00_abc 1; have h2 := hp10_abc 1; simp only [one_mul] at h1 h2; have hprod : Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcos_a_nn hcos_b_nn) hcos_c_np; linarith only [h1, h2, hprod])
    rcases (hp10_nn 1).eq_or_lt with h10z | h10p
    · have h00z : p00 1 = 0 := le_antisymm (by linarith only [hp00_le_10, h10z]) (hp00_nn 1)
      have hd00z : d00 = 0 := localMin_zero_deriv hp00_nn hdp00 h00z; have hd10z : d10 = 0 := localMin_zero_deriv hp10_nn hdp10 h10z.symm; simp [a00, a10, M, dM, h00z, ← h10z, hd00z, hd10z]
    · have hMp : 0 < M := by dsimp [M]; linarith only [hp00_nn 1, h10p]
      rcases (hp00_nn 1).eq_or_lt with h00z | h00p
      · have hd00z : d00 = 0 := localMin_zero_deriv hp00_nn hdp00 h00z.symm
        have ha00z : a00 = 0 := (by dsimp [a00]; rw [← h00z, hd00z]; ring); have hMeq : M = p10 1 := (by dsimp [M]; linarith only [h00z]); have ha10eq : a10 = 2 * M - dM := (by dsimp [a10, M, dM]; linarith only [h00z, hd00z])
        rw [ha00z, zero_mul, zero_add, ha10eq, hMeq, sub_self]
      · have hrew : a00 * (-log (p00 1)) + a10 * (-log (p10 1)) - (2 * M - dM) * (-log M) = (2 * M - dM) * log (M / p10 1) + a00 * log (p10 1 / p00 1) := by rw [log_div hMp.ne' h10p.ne', log_div h10p.ne' h00p.ne']; have hsum : a00 + a10 = 2 * M - dM := (by dsimp [a00, a10, M, dM]; ring); rw [← hsum]; ring
        rw [hrew]; exact add_nonneg (mul_nonneg h2M_nn (log_nonneg ((one_le_div h10p).mpr (by dsimp [M]; linarith only [hp00_nn 1]))))
          (mul_nonneg ha00_nn (log_nonneg ((one_le_div h00p).mpr hp00_le_10)))
  have hP3 : 0 ≤ a01 * (-log (p01 1)) + a11 * (-log (p11 1)) - (2 * Y - dY) * (-log Y) := by
    have hp01_le_11 : p01 1 ≤ p11 1 := (by have h1 := hp01_abc 1; have h2 := hp11_abc 1; simp only [one_mul] at h1 h2; have hprod : Real.sin (a / 2) * Real.sin (b / 2) * Real.cos c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin_a_nn hsin_b_nn) hcos_c_np; linarith only [h1, h2, hprod])
    rcases (hp11_nn 1).eq_or_lt with h11z | h11p
    · have h01z : p01 1 = 0 := le_antisymm (by linarith only [hp01_le_11, h11z]) (hp01_nn 1)
      have hd01z : d01 = 0 := localMin_zero_deriv hp01_nn hdp01 h01z; have hd11z : d11 = 0 := localMin_zero_deriv hp11_nn hdp11 h11z.symm; simp [a01, a11, Y, dY, h01z, ← h11z, hd01z, hd11z]
    · have hYp : 0 < Y := by dsimp [Y]; linarith only [hp01_nn 1, h11p]
      rcases (hp01_nn 1).eq_or_lt with h01z | h01p
      · have hd01z : d01 = 0 := localMin_zero_deriv hp01_nn hdp01 h01z.symm
        have ha01z : a01 = 0 := (by dsimp [a01]; rw [← h01z, hd01z]; ring); have hYeq : Y = p11 1 := (by dsimp [Y]; linarith only [h01z]); have ha11eq : a11 = 2 * Y - dY := (by dsimp [a11, Y, dY]; linarith only [h01z, hd01z])
        rw [ha01z, zero_mul, zero_add, ha11eq, hYeq, sub_self]
      · have hrew : a01 * (-log (p01 1)) + a11 * (-log (p11 1)) - (2 * Y - dY) * (-log Y) = (2 * Y - dY) * h2 (p01 1 / Y) - ((d01 * Y - p01 1 * dY) / Y) * log (p11 1 / p01 1) := by
          have h1mq : 1 - p01 1 / Y = p11 1 / Y := (by dsimp [Y]; field_simp [hYp.ne']; ring); unfold h2 negMulLog; rw [h1mq, log_div h01p.ne' hYp.ne', log_div h11p.ne' hYp.ne', log_div h11p.ne' h01p.ne']; dsimp [a01, a11, Y, dY]; field_simp [hYp.ne']; ring
        rw [hrew]
        have hh2_nn : 0 ≤ h2 (p01 1 / Y) := by
          have hq0 : 0 < p01 1 / Y := div_pos h01p hYp; have hq1 : p01 1 / Y < 1 := (div_lt_one hYp).mpr (by dsimp [Y]; linarith only [h11p]); unfold h2 negMulLog; have h1 := mul_nonpos_of_nonneg_of_nonpos hq0.le (log_nonpos hq0.le hq1.le)
          have h1m0 : 0 ≤ 1 - p01 1 / Y := (by linarith only [hq1]); have h1m1 : 1 - p01 1 / Y ≤ 1 := (by linarith only [hq0]); have h2' := mul_nonpos_of_nonneg_of_nonpos h1m0 (log_nonpos h1m0 h1m1); linarith only [h1, h2']
        have hlog_nn : 0 ≤ log (p11 1 / p01 1) := log_nonneg ((one_le_div h01p).mpr hp01_le_11)
        have hnum_np : d01 * Y - p01 1 * dY ≤ 0 := by
          have hdiff_fn : (fun s => p01 s - p11 s) = fun s => Real.sin (s * (a / 2)) * Real.sin (s * (b / 2)) * Real.cos (s * c) := funext fun s => by have h1 := hp01_abc s; have h2 := hp11_abc s; rw [show s * (a / 2) = s * a / 2 by ring, show s * (b / 2) = s * b / 2 by ring]; linarith only [h1, h2]
          have hd_diff1 : HasDerivAt (fun s => p01 s - p11 s) (d01 - d11) 1 := hdp01.fun_sub hdp11; have hd_diff2 : HasDerivAt (fun s => Real.sin (s * (a / 2)) * Real.sin (s * (b / 2)) * Real.cos (s * c))
              (((a / 2) * Real.cos (a / 2) * Real.sin (b / 2) + (b / 2) * Real.sin (a / 2) * Real.cos (b / 2)) * Real.cos c - c * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin c) 1 :=
            (((hd_sin_mul (a / 2)).fun_mul (hd_sin_mul (b / 2))).fun_mul (hd_cos_mul c)).congr_deriv (by simp only [one_mul]; ring)
          rw [hdiff_fn] at hd_diff1; have hd_eq := hd_diff1.unique hd_diff2
          have hdY_half : dY = (a / 2) * Real.sin (a / 2) * Real.cos (a / 2) + (b / 2) * Real.sin (b / 2) * Real.cos (b / 2) := (by have ha_s := Real.sin_two_mul (a / 2); have hb_s := Real.sin_two_mul (b / 2); rw [show 2 * (a / 2) = a by ring] at ha_s; rw [show 2 * (b / 2) = b by ring] at hb_s; rw [hdY_eq, ha_s, hb_s]; ring)
          have hdiff_val : p01 1 - p11 1 = Real.sin (a / 2) * Real.sin (b / 2) * Real.cos c := (by have := congrFun hdiff_fn 1; simpa only [one_mul] using this)
          have hfact : 4 * (d01 * Y - p01 1 * dY) = (Real.sin (b / 2) ^ 2 - Real.sin (a / 2) ^ 2) * ((a / 2) * Real.cos (a / 2) * Real.sin (b / 2) - (b / 2) * Real.sin (a / 2) * Real.cos (b / 2)) * Real.cos c - 2 * c * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin c * Y := by
            have h1 : 2 * (d01 * Y - p01 1 * dY) = (d01 - d11) * Y - (p01 1 - p11 1) * dY := (by dsimp [Y, dY]; ring); rw [show 4 * (d01 * Y - p01 1 * dY) = 2 * (2 * (d01 * Y - p01 1 * dY)) by ring, h1, hd_eq, hdiff_val, hdY_half, hY_abc]; ring
          have hrho_nn : 0 ≤ (Real.sin (b / 2) ^ 2 - Real.sin (a / 2) ^ 2) * ((a / 2) * Real.cos (a / 2) * Real.sin (b / 2) - (b / 2) * Real.sin (a / 2) * Real.cos (b / 2)) := by
            rcases le_total (a / 2) (b / 2) with hle | hge
            · have hs_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha_half.1, Real.pi_pos]) hb_half.2 hle
              have hcot := sin_cot_antitone_pair ha_half.1 hle hb_half.2; exact mul_nonneg (by nlinarith only [hs_le, hsin_a_nn, hsin_b_nn]) (by linarith only [hcot])
            · have hs_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hb_half.1, Real.pi_pos]) ha_half.2 hge
              have hcot := sin_cot_antitone_pair hb_half.1 hge ha_half.2; exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith only [hs_le, hsin_a_nn, hsin_b_nn]) (by linarith only [hcot])
          have ht1 := mul_nonpos_of_nonneg_of_nonpos hrho_nn hcos_c_np
          have ht2 : 0 ≤ 2 * c * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin c * Y := (by have hsc : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hc_ge, Real.pi_pos]) hc_pi; have hc0 : 0 ≤ c := (by linarith only [hc_ge, Real.pi_pos]); positivity)
          linarith only [hfact, ht1, ht2]
        have hterm2 := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum_np hYp.le) hlog_nn; linarith only [mul_nonneg h2Y_nn hh2_nn, hterm2]
  linarith only [hP1, hP2, hP3]
private lemma omega2_case_le {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc_lb : (a + b) / 2 ≤ c) (hc_le : c ≤ π / 2)
    {p00 p10 p01 p11 : ℝ → ℝ} {d00 d10 d01 d11 : ℝ}
    (_hp00_nn : ∀ t, 0 ≤ p00 t) (hp10_nn : ∀ t, 0 ≤ p10 t) (hp01_nn : ∀ t, 0 ≤ p01 t) (hp11_nn : ∀ t, 0 ≤ p11 t)
    (hdp10 : HasDerivAt p10 d10 1) (hdp01 : HasDerivAt p01 d01 1) (hdp11 : HasDerivAt p11 d11 1)
    (hp00_abc : ∀ s, 4 * p00 s = Real.cos (s * a / 2) ^ 2 + Real.cos (s * b / 2) ^ 2 + 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c))
    (hp10_abc : ∀ s, 4 * p10 s = Real.cos (s * a / 2) ^ 2 + Real.cos (s * b / 2) ^ 2 - 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c))
    (hp01_abc : ∀ s, 4 * p01 s = Real.sin (s * a / 2) ^ 2 + Real.sin (s * b / 2) ^ 2 + 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c))
    (hp11_abc : ∀ s, 4 * p11 s = Real.sin (s * a / 2) ^ 2 + Real.sin (s * b / 2) ^ 2 - 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c))
    (hsum_p : p00 1 + p10 1 + p01 1 + p11 1 = 1) (hd_sum : d00 + d10 + d01 + d11 = 0)
    (ha10_nn : 0 ≤ 2 * p10 1 - d10) (ha01_nn : 0 ≤ 2 * p01 1 - d01)
    (ha1011_nn : 0 ≤ (2 * p10 1 - d10) + (2 * p11 1 - d11))
    (ha0111_nn : 0 ≤ (2 * p01 1 - d01) + (2 * p11 1 - d11)) :
    0 ≤ (2 * p00 1 - d00) * (-log (p00 1)) + (2 * p10 1 - d10) * (-log (p10 1)) + (2 * p01 1 - d01) * (-log (p01 1)) + (2 * p11 1 - d11) * (-log (p11 1)) := by
  set a00 := 2 * p00 1 - d00; set a10 := 2 * p10 1 - d10; set a01 := 2 * p01 1 - d01; set a11 := 2 * p11 1 - d11; have ha_sum : a00 + a10 + a01 + a11 = 2 := (by dsimp [a00, a10, a01, a11]; linarith only [hsum_p, hd_sum])
  have ha_half : 0 ≤ a / 2 ∧ a / 2 ≤ π / 2 := ⟨by linarith only [ha0], by linarith only [hb0, hc_lb, hc_le]⟩
  have hb_half : 0 ≤ b / 2 ∧ b / 2 ≤ π / 2 := ⟨by linarith only [hb0], by linarith only [ha0, hc_lb, hc_le]⟩
  have hc_half : 0 ≤ c / 2 ∧ c / 2 ≤ π / 2 := ⟨by linarith only [ha0, hb0, hc_lb], by linarith only [hc_le, Real.pi_pos]⟩
  have hcos_c_nn : 0 ≤ Real.cos c := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha0, hb0, hc_lb, Real.pi_pos], hc_le⟩; have hcos_a_nn : 0 ≤ Real.cos (a / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha_half.1, Real.pi_pos], ha_half.2⟩
  have hcos_b_nn : 0 ≤ Real.cos (b / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hb_half.1, Real.pi_pos], hb_half.2⟩; have hsin_a_nn : 0 ≤ Real.sin (a / 2) := Real.sin_nonneg_of_nonneg_of_le_pi ha_half.1 (by linarith only [ha_half.2, Real.pi_pos])
  have hsin_b_nn : 0 ≤ Real.sin (b / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hb_half.1 (by linarith only [hb_half.2, Real.pi_pos])
  have hp10_le_00 : p10 1 ≤ p00 1 := (by have h1 := hp00_abc 1; have h2 := hp10_abc 1; simp only [one_mul] at h1 h2; have : 0 ≤ Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c := (by positivity); linarith only [h1, h2, this])
  have hp11_le_01 : p11 1 ≤ p01 1 := (by have h1 := hp01_abc 1; have h2 := hp11_abc 1; simp only [one_mul] at h1 h2; have : 0 ≤ Real.sin (a / 2) * Real.sin (b / 2) * Real.cos c := (by positivity); linarith only [h1, h2, this])
  have hp01_le_00 : p01 1 ≤ p00 1 := by
    have h1 := hp00_abc 1; have h2 := hp01_abc 1; simp only [one_mul] at h1 h2
    have hdiff : 4 * (p00 1 - p01 1) = 2 * Real.cos ((a + b) / 2) * (Real.cos ((a - b) / 2) + Real.cos c) := by
      have ha2 : Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 = Real.cos a := (by have := Real.cos_two_mul (a / 2); rw [show 2 * (a / 2) = a by ring] at this; linarith only [this, Real.sin_sq_add_cos_sq (a / 2)])
      have hb2 : Real.cos (b / 2) ^ 2 - Real.sin (b / 2) ^ 2 = Real.cos b := (by have := Real.cos_two_mul (b / 2); rw [show 2 * (b / 2) = b by ring] at this; linarith only [this, Real.sin_sq_add_cos_sq (b / 2)])
      have hcab : Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2) = Real.cos ((a + b) / 2) := (by rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.cos_add])
      have hsum_c : Real.cos a + Real.cos b = 2 * Real.cos ((a + b) / 2) * Real.cos ((a - b) / 2) := by
        have hadd := Real.cos_add ((a + b) / 2) ((a - b) / 2); have hsub := Real.cos_sub ((a + b) / 2) ((a - b) / 2); rw [show (a + b) / 2 + (a - b) / 2 = a by ring] at hadd; rw [show (a + b) / 2 - (a - b) / 2 = b by ring] at hsub; linarith only [hadd, hsub]
      rw [show 4 * (p00 1 - p01 1) = 4 * p00 1 - 4 * p01 1 by ring, h1, h2]
      rw [show Real.cos (a / 2) ^ 2 + Real.cos (b / 2) ^ 2 + 2 * Real.cos (a / 2) * Real.cos (b / 2) * Real.cos c - (Real.sin (a / 2) ^ 2 + Real.sin (b / 2) ^ 2 + 2 * Real.sin (a / 2) * Real.sin (b / 2) * Real.cos c) = (Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2) + (Real.cos (b / 2) ^ 2 - Real.sin (b / 2) ^ 2) +
            2 * (Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2)) * Real.cos c by ring,
        ha2, hb2, hcab, hsum_c]; ring
    have hcp : 0 ≤ Real.cos ((a + b) / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha0, hb0, Real.pi_pos], by linarith only [hc_lb, hc_le]⟩
    have hcm : 0 ≤ Real.cos ((a - b) / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha0, hb_half.2], by linarith only [hb0, ha_half.2]⟩
    linarith only [hdiff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hcp) (add_nonneg hcm hcos_c_nn)]
  have hp00_ge : 1 / 4 ≤ p00 1 := (by linarith only [hsum_p, hp10_le_00, hp01_le_00, hp11_le_01]); have hp00_pos : 0 < p00 1 := (by linarith only [hp00_ge]); have hp00_le1 : p00 1 ≤ 1 := (by linarith only [hsum_p, hp10_nn 1, hp01_nn 1, hp11_nn 1])
  have hterm_log : ∀ (p : ℝ → ℝ) (dp ag : ℝ), (∀ t, 0 ≤ p t) → HasDerivAt p dp 1 → ag = 2 * p 1 - dp → p 1 ≤ p00 1 → ag * (-log (p 1)) - ag * (-log (p00 1)) = if p 1 = 0 then 0 else ag * log (p00 1 / p 1) := fun p dp ag hp hdp hag _ => by
    by_cases hpz : p 1 = 0
    · have hdpz := localMin_zero_deriv hp hdp hpz
      have hag0 : ag = 0 := (by rw [hag, hpz, hdpz]; ring); rw [if_pos hpz, hag0]; ring
    · rw [if_neg hpz, log_div hp00_pos.ne' hpz]; ring
  have hexpand : a00 * (-log (p00 1)) + a10 * (-log (p10 1)) + a01 * (-log (p01 1)) + a11 * (-log (p11 1)) = 2 * (-log (p00 1)) + (if p10 1 = 0 then 0 else a10 * log (p00 1 / p10 1)) + (if p01 1 = 0 then 0 else a01 * log (p00 1 / p01 1)) + (if p11 1 = 0 then 0 else a11 * log (p00 1 / p11 1)) := by
    have h1 := hterm_log p10 d10 a10 hp10_nn hdp10 rfl hp10_le_00; have h2 := hterm_log p01 d01 a01 hp01_nn hdp01 rfl hp01_le_00; have h3 := hterm_log p11 d11 a11 hp11_nn hdp11 rfl (hp11_le_01.trans hp01_le_00)
    have hmul : (a00 + a10 + a01 + a11) * (-log (p00 1)) = 2 * (-log (p00 1)) := (by rw [ha_sum]); linarith only [h1, h2, h3, hmul]
  rw [hexpand]; have hlog00_nn : 0 ≤ -log (p00 1) := neg_nonneg.mpr (log_nonpos hp00_pos.le hp00_le1)
  have ht10_nn : 0 ≤ if p10 1 = 0 then 0 else a10 * log (p00 1 / p10 1) := by
    split_ifs with h0; exact le_rfl
    exact mul_nonneg ha10_nn (log_nonneg ((one_le_div (lt_of_le_of_ne (hp10_nn 1) (Ne.symm h0))).mpr hp10_le_00))
  have ht01_nn : 0 ≤ if p01 1 = 0 then 0 else a01 * log (p00 1 / p01 1) := by
    split_ifs with h0; exact le_rfl
    exact mul_nonneg ha01_nn (log_nonneg ((one_le_div (lt_of_le_of_ne (hp01_nn 1) (Ne.symm h0))).mpr hp01_le_00))
  by_cases ha11_nn : 0 ≤ a11
  · have ht11_nn : 0 ≤ if p11 1 = 0 then 0 else a11 * log (p00 1 / p11 1) := by
      split_ifs with h0; exact le_rfl
      exact mul_nonneg ha11_nn (log_nonneg ((one_le_div (lt_of_le_of_ne (hp11_nn 1) (Ne.symm h0))).mpr (hp11_le_01.trans hp01_le_00)))
    linarith only [hlog00_nn, ht10_nn, ht01_nn, ht11_nn]
  · push Not at ha11_nn
    set s := -a11; have hs_pos : 0 < s := (by linarith only [ha11_nn])
    have hp11_pos : 0 < p11 1 := by
      rcases (hp11_nn 1).eq_or_lt with h0 | hpos
      · exfalso; have hd11z := localMin_zero_deriv hp11_nn hdp11 h0.symm
        have : a11 = 0 := (by dsimp [a11]; rw [← h0, hd11z]; ring); linarith only [ha11_nn, this]
      · exact hpos
    have hp01_pos : 0 < p01 1 := lt_of_lt_of_le hp11_pos hp11_le_01
    have hp10_pos : 0 < p10 1 := by
      rcases (hp10_nn 1).eq_or_lt with h0 | hpos
      · exfalso; have hd10z := localMin_zero_deriv hp10_nn hdp10 h0.symm
        have : a10 = 0 := (by dsimp [a10]; rw [← h0, hd10z]; ring); linarith only [ha1011_nn, ha11_nn, this]
      · exact hpos
    rw [if_neg hp10_pos.ne', if_neg hp01_pos.ne', if_neg hp11_pos.ne']; have hl10_nn : 0 ≤ log (p00 1 / p10 1) := log_nonneg ((one_le_div hp10_pos).mpr hp10_le_00); have hl01_nn : 0 ≤ log (p00 1 / p01 1) := log_nonneg ((one_le_div hp01_pos).mpr hp01_le_00)
    have hcomb_s : a10 * log (p00 1 / p10 1) + a01 * log (p00 1 / p01 1) + a11 * log (p00 1 / p11 1) ≥ -s * log (p10 1 * p01 1 / (p00 1 * p11 1)) := by
      have h1 := mul_le_mul_of_nonneg_right (by dsimp [s]; linarith only [ha1011_nn] : s ≤ a10) hl10_nn; have h2 := mul_le_mul_of_nonneg_right (by dsimp [s]; linarith only [ha0111_nn] : s ≤ a01) hl01_nn
      have hlog_eq : log (p10 1 * p01 1 / (p00 1 * p11 1)) = log (p00 1 / p11 1) - log (p00 1 / p10 1) - log (p00 1 / p01 1) := by
        rw [log_div (mul_pos hp10_pos hp01_pos).ne' (mul_pos hp00_pos hp11_pos).ne', log_mul hp10_pos.ne' hp01_pos.ne', log_mul hp00_pos.ne' hp11_pos.ne', log_div hp00_pos.ne' hp11_pos.ne', log_div hp00_pos.ne' hp10_pos.ne', log_div hp00_pos.ne' hp01_pos.ne']; ring
      rw [hlog_eq]; dsimp [s]; linarith only [h1, h2]
    by_cases hprod : p10 1 * p01 1 ≤ p00 1 * p11 1
    · have hln : log (p10 1 * p01 1 / (p00 1 * p11 1)) ≤ 0 := log_nonpos (div_nonneg (mul_nonneg hp10_pos.le hp01_pos.le) (mul_nonneg hp00_pos.le hp11_pos.le))
          ((div_le_one (mul_pos hp00_pos hp11_pos)).mpr hprod)
      linarith only [hcomb_s, hlog00_nn, mul_nonpos_of_nonneg_of_nonpos hs_pos.le hln]
    · push Not at hprod
      have hd11_le : d11 ≤ 4 * p11 1 := by
        let A : ℝ → ℝ := fun t => (Real.sin (t * (a / 2)) - Real.sin (t * (b / 2))) ^ 2
        let B : ℝ → ℝ := fun t => 4 * Real.sin (t * (a / 2)) * Real.sin (t * (b / 2)) * Real.sin (t * (c / 2)) ^ 2
        have h4p11 : (fun t => 4 * p11 t) = fun t => A t + B t := funext fun t => by
          rw [hp11_abc t]; dsimp [A, B]
          have hct : Real.cos (t * c) = 1 - 2 * Real.sin (t * (c / 2)) ^ 2 := by
            have h := Real.cos_two_mul (t * (c / 2)); rw [show 2 * (t * (c / 2)) = t * c by ring] at h
            linarith only [h, Real.sin_sq_add_cos_sq (t * (c / 2))]
          rw [hct, show t * a / 2 = t * (a / 2) by ring, show t * b / 2 = t * (b / 2) by ring]; ring
        have hda := hd_sin_mul (a / 2); have hdb := hd_sin_mul (b / 2); have hdc := hd_sin_mul (c / 2); set dA := 2 * (Real.sin (a / 2) - Real.sin (b / 2)) * ((a / 2) * Real.cos (a / 2) - (b / 2) * Real.cos (b / 2))
        set dB := 4 * ((a / 2) * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2 + (b / 2) * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 + 2 * (c / 2) * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) * Real.cos (c / 2))
        have hdA : HasDerivAt A dA 1 := ((hda.fun_sub hdb).pow 2).congr_deriv (by dsimp [dA]; simp only [one_mul]; ring); have hdB : HasDerivAt B dB 1 := ((((hda.const_mul 4).fun_mul hdb).fun_mul (hdc.pow 2))).congr_deriv (by dsimp [dB]; simp only [one_mul]; ring)
        have hd4 : HasDerivAt (fun t => 4 * p11 t) (4 * d11) 1 := hdp11.const_mul 4; rw [h4p11] at hd4; have hdeq : 4 * d11 = dA + dB := hd4.unique (hdA.fun_add hdB)
        have hA_le : dA ≤ 4 * A 1 := by
          have hfact : 4 * A 1 - dA = 2 * (Real.sin (a / 2) - Real.sin (b / 2)) * ((2 * Real.sin (a / 2) - (a / 2) * Real.cos (a / 2)) - (2 * Real.sin (b / 2) - (b / 2) * Real.cos (b / 2))) := (by dsimp [A, dA]; simp only [one_mul]; ring)
          suffices hnn : 0 ≤ 4 * A 1 - dA by linarith only [hnn]
          rw [hfact]; rcases le_total (a / 2) (b / 2) with hle | hge
          · have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ha_half.1, Real.pi_pos]) hb_half.2 hle
            have hm := two_sin_sub_cos_monoOn ha_half hb_half hle; nlinarith only [hs, hm]
          · have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hb_half.1, Real.pi_pos]) ha_half.2 hge
            have hm := two_sin_sub_cos_monoOn hb_half ha_half hge; nlinarith only [hs, hm]
        have hB_le : dB ≤ 4 * B 1 := by
          have hca := mul_cos_le_sin ha_half.1 ha_half.2; have hcb := mul_cos_le_sin hb_half.1 hb_half.2; have hcc := mul_cos_le_sin hc_half.1 hc_half.2
          have hsin_c_nn : 0 ≤ Real.sin (c / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hc_half.1 (by linarith only [hc_half.2, Real.pi_pos])
          have h1 : (a / 2) * Real.cos (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2 ≤ Real.sin (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2 := (by have := mul_le_mul_of_nonneg_right hca (mul_nonneg hsin_b_nn (sq_nonneg (Real.sin (c / 2)))); linarith only [this])
          have h2 : (b / 2) * Real.sin (a / 2) * Real.cos (b / 2) * Real.sin (c / 2) ^ 2 ≤ Real.sin (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2 := (by have := mul_le_mul_of_nonneg_right hcb (mul_nonneg hsin_a_nn (sq_nonneg (Real.sin (c / 2)))); linarith only [this])
          have h3 : (c / 2) * Real.sin (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) * Real.cos (c / 2) ≤ Real.sin (a / 2) * Real.sin (b / 2) * Real.sin (c / 2) ^ 2 := (by have := mul_le_mul_of_nonneg_right hcc (mul_nonneg (mul_nonneg hsin_a_nn hsin_b_nn) hsin_c_nn); linarith only [this])
          dsimp [B, dB]; simp only [one_mul]; linarith only [h1, h2, h3]
        have hval : 4 * p11 1 = A 1 + B 1 := congrFun h4p11 1; linarith only [hdeq, hA_le, hB_le, hval]
      have hs_le : s ≤ 2 * p11 1 := (by dsimp [s, a11]; linarith only [hd11_le]); set C := p10 1 * p01 1 / p00 1; have hC_pos : 0 < C := div_pos (mul_pos hp10_pos hp01_pos) hp00_pos
      have hlog_pos : 0 ≤ log (C / p11 1) := log_nonneg ((one_le_div hp11_pos).mpr (by dsimp [C]; rw [le_div_iff₀ hp00_pos]; linarith only [hprod])); have hmul_s : s * log (C / p11 1) ≤ 2 * p11 1 * log (C / p11 1) := mul_le_mul_of_nonneg_right hs_le hlog_pos
      have hxe : p11 1 * log (C / p11 1) ≤ C / Real.exp 1 := by
        have h := log_le_sub_one_of_pos (div_pos hC_pos (mul_pos (Real.exp_pos 1) hp11_pos)); rw [log_div hC_pos.ne' (mul_pos (Real.exp_pos 1) hp11_pos).ne', log_mul (Real.exp_pos 1).ne' hp11_pos.ne', Real.log_exp] at h; rw [log_div hC_pos.ne' hp11_pos.ne']
        have hm := mul_le_mul_of_nonneg_left h hp11_pos.le; have hsimp : p11 1 * (C / (Real.exp 1 * p11 1) - 1) = C / Real.exp 1 - p11 1 := (by field_simp [hp11_pos.ne', (Real.exp_pos 1).ne']); linarith only [hm, hsimp]
      set v := 1 - p00 1; have hv0 : 0 ≤ v := (by dsimp [v]; linarith only [hp00_le1]); have hv34 : v ≤ 3 / 4 := (by dsimp [v]; linarith only [hp00_ge])
      have hC_le : C ≤ v ^ 2 / (4 * (1 - v)) := by
        have hp_sum : p10 1 + p01 1 ≤ v := (by dsimp [v]; linarith only [hsum_p, hp11_pos]); have hprod_le : p10 1 * p01 1 ≤ v ^ 2 / 4 := (by nlinarith only [hp_sum, sq_nonneg (p10 1 - p01 1), hv0, hp10_pos, hp01_pos]); have h1mv : 1 - v = p00 1 := (by dsimp [v]; ring)
        dsimp [C]; rw [h1mv, div_le_div_iff₀ hp00_pos (by positivity)]; nlinarith only [hprod_le, hp00_pos]
      have hlog_v : v ≤ -log (p00 1) := (by have := log_le_sub_one_of_pos hp00_pos; dsimp [v]; linarith only [this]); have hexp_gt2 : (2 : ℝ) < Real.exp 1 := (by linarith only [add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
      have hfinal : 2 * (C / Real.exp 1) ≤ 2 * v := by
        have h1 : C ≤ v * Real.exp 1 := by
          refine hC_le.trans ?_; rw [div_le_iff₀ (by linarith only [hv34] : 0 < 4 * (1 - v))]
          have h4 : 2 ≤ 4 * (1 - v) * Real.exp 1 := (by nlinarith only [hv34, hexp_gt2]); nlinarith only [hv0, hv34, h4]
        linarith only [(div_le_iff₀ (Real.exp_pos 1)).mpr h1]
      have hC_div : C / p11 1 = p10 1 * p01 1 / (p00 1 * p11 1) := (by dsimp [C]; rw [div_div]); rw [hC_div] at hmul_s hxe; linarith only [hcomb_s, hmul_s, hxe, hfinal, hlog_v]
private lemma omega2_sorted_flow {φ0 φ1 φ2 φ3 : ℝ}
    (h0 : φ0 = 0) (h01 : φ0 ≤ φ1) (h12 : φ1 ≤ φ2) (h23 : φ2 ≤ φ3) (h3 : φ3 ≤ π) :
    let z (s : ℝ) : Fin 4 → ℂ := ![expI (s * φ0), expI (s * φ1), expI (s * φ2), expI (s * φ3)]
    let p00 s := ‖(4 : ℂ)⁻¹ * (z s 0 + z s 1 + z s 2 + z s 3)‖ ^ 2
    let p10 s := ‖(4 : ℂ)⁻¹ * (z s 0 + z s 1 - z s 2 - z s 3)‖ ^ 2
    let p01 s := ‖(4 : ℂ)⁻¹ * (z s 0 - z s 1 + z s 2 - z s 3)‖ ^ 2
    let p11 s := ‖(4 : ℂ)⁻¹ * (z s 0 - z s 1 - z s 2 + z s 3)‖ ^ 2
    let H s := negMulLog (p00 s) + negMulLog (p10 s) + negMulLog (p01 s) + negMulLog (p11 s)
    deriv H 1 ≤ 2 * H 1 := by
  intro z p00 p10 p01 p11 H
  set x := φ1 - φ0; set y := φ2 - φ1; set w := φ3 - φ2; have hx0 : 0 ≤ x := (by linarith); have hy0 : 0 ≤ y := (by linarith); have hw0 : 0 ≤ w := (by linarith); have hxyw : x + y + w ≤ π := (by dsimp [x, y, w]; linarith)
  set a := x; set b := w; set c := ((φ2 + φ3) - (φ0 + φ1)) / 2; have hc_eq : c = y + (a + b) / 2 := (by dsimp [c, a, b, x, y, w]; ring); have hc_lb : (a + b) / 2 ≤ c := (by linarith); have hc_ub : c + (a + b) / 2 ≤ π := (by linarith); have hc_le_pi : c ≤ π := (by linarith)
  have hnorm_sum4 : ∀ (s1 s2 s3 : ℝ) (_ : s1 ^ 2 = 1) (_ : s2 ^ 2 = 1) (_ : s3 ^ 2 = 1) (s : ℝ), ‖(4 : ℂ)⁻¹ * (z s 0 + (s1 : ℂ) * z s 1 + (s2 : ℂ) * z s 2 + (s3 : ℂ) * z s 3)‖ ^ 2 = (4 + 2 * (s1 * Real.cos (s * x) + s2 * Real.cos (s * (x + y)) + s3 * Real.cos (s * (x + y + w)) +
        s1 * s2 * Real.cos (s * y) + s1 * s3 * Real.cos (s * (y + w)) + s2 * s3 * Real.cos (s * w))) / 16 := by
    intro s1 s2 s3 hs1 hs2 hs3 s
    rw [norm_mul, mul_pow, norm_inv, show ‖(4 : ℂ)‖ = 4 by norm_num]
    set W : ℂ := z s 0 + (s1 : ℂ) * z s 1 + (s2 : ℂ) * z s 2 + (s3 : ℂ) * z s 3; have hre_z : ∀ k : Fin 4, (z s k).re = Real.cos (s * ![φ0, φ1, φ2, φ3] k) := fun k => by fin_cases k <;> exact expI_re _
    have him_z : ∀ k : Fin 4, (z s k).im = Real.sin (s * ![φ0, φ1, φ2, φ3] k) := fun k => by
      have him : ∀ t : ℝ, (expI t).im = Real.sin t := fun t => by unfold expI; rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      fin_cases k <;> exact him _
    have hWre : W.re = Real.cos (s * φ0) + s1 * Real.cos (s * φ1) + s2 * Real.cos (s * φ2) + s3 * Real.cos (s * φ3) := (by dsimp [W]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_z]; rfl)
    have hWim : W.im = Real.sin (s * φ0) + s1 * Real.sin (s * φ1) + s2 * Real.sin (s * φ2) + s3 * Real.sin (s * φ3) := (by dsimp [W]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_z]; rfl)
    have hnormW : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := (by rw [Complex.sq_norm, Complex.normSq_apply]; ring); rw [hnormW, hWre, hWim]; have hc0 := Real.sin_sq_add_cos_sq (s * φ0); have hc1 := Real.sin_sq_add_cos_sq (s * φ1)
    have hc2 := Real.sin_sq_add_cos_sq (s * φ2); have hc3 := Real.sin_sq_add_cos_sq (s * φ3)
    have h01 : Real.cos (s * φ0) * Real.cos (s * φ1) + Real.sin (s * φ0) * Real.sin (s * φ1) = Real.cos (s * x) := (by rw [← Real.cos_sub, show s * φ0 - s * φ1 = -(s * x) by dsimp [x]; ring, Real.cos_neg])
    have h02 : Real.cos (s * φ0) * Real.cos (s * φ2) + Real.sin (s * φ0) * Real.sin (s * φ2) = Real.cos (s * (x + y)) := (by rw [← Real.cos_sub, show s * φ0 - s * φ2 = -(s * (x + y)) by dsimp [x, y]; ring, Real.cos_neg])
    have h03 : Real.cos (s * φ0) * Real.cos (s * φ3) + Real.sin (s * φ0) * Real.sin (s * φ3) = Real.cos (s * (x + y + w)) := (by rw [← Real.cos_sub, show s * φ0 - s * φ3 = -(s * (x + y + w)) by dsimp [x, y, w]; ring, Real.cos_neg])
    have h12 : Real.cos (s * φ1) * Real.cos (s * φ2) + Real.sin (s * φ1) * Real.sin (s * φ2) = Real.cos (s * y) := (by rw [← Real.cos_sub, show s * φ1 - s * φ2 = -(s * y) by dsimp [y]; ring, Real.cos_neg])
    have h13 : Real.cos (s * φ1) * Real.cos (s * φ3) + Real.sin (s * φ1) * Real.sin (s * φ3) = Real.cos (s * (y + w)) := (by rw [← Real.cos_sub, show s * φ1 - s * φ3 = -(s * (y + w)) by dsimp [y, w]; ring, Real.cos_neg])
    have h23 : Real.cos (s * φ2) * Real.cos (s * φ3) + Real.sin (s * φ2) * Real.sin (s * φ3) = Real.cos (s * w) := (by rw [← Real.cos_sub, show s * φ2 - s * φ3 = -(s * w) by dsimp [w]; ring, Real.cos_neg])
    have hexp : (Real.cos (s * φ0) + s1 * Real.cos (s * φ1) + s2 * Real.cos (s * φ2) + s3 * Real.cos (s * φ3)) ^ 2 + (Real.sin (s * φ0) + s1 * Real.sin (s * φ1) + s2 * Real.sin (s * φ2) + s3 * Real.sin (s * φ3)) ^ 2 = (Real.sin (s * φ0) ^ 2 + Real.cos (s * φ0) ^ 2) + s1 ^ 2 * (Real.sin (s * φ1) ^ 2 + Real.cos (s * φ1) ^ 2) +
        s2 ^ 2 * (Real.sin (s * φ2) ^ 2 + Real.cos (s * φ2) ^ 2) +
        s3 ^ 2 * (Real.sin (s * φ3) ^ 2 + Real.cos (s * φ3) ^ 2) +
        2 * (s1 * (Real.cos (s * φ0) * Real.cos (s * φ1) + Real.sin (s * φ0) * Real.sin (s * φ1)) + s2 * (Real.cos (s * φ0) * Real.cos (s * φ2) + Real.sin (s * φ0) * Real.sin (s * φ2)) + s3 * (Real.cos (s * φ0) * Real.cos (s * φ3) + Real.sin (s * φ0) * Real.sin (s * φ3)) +
          s1 * s2 * (Real.cos (s * φ1) * Real.cos (s * φ2) + Real.sin (s * φ1) * Real.sin (s * φ2)) +
          s1 * s3 * (Real.cos (s * φ1) * Real.cos (s * φ3) + Real.sin (s * φ1) * Real.sin (s * φ3)) +
          s2 * s3 * (Real.cos (s * φ2) * Real.cos (s * φ3) + Real.sin (s * φ2) * Real.sin (s * φ3))) := by ring
    rw [hexp, hc0, hc1, hc2, hc3, hs1, hs2, hs3, h01, h02, h03, h12, h13, h23]; ring
  have hp00_cos : ∀ s, p00 s = (4 + 2 * (Real.cos (s * x) + Real.cos (s * (x + y)) + Real.cos (s * (x + y + w)) + Real.cos (s * y) + Real.cos (s * (y + w)) + Real.cos (s * w))) / 16 := fun s => by have h := hnorm_sum4 1 1 1 (by norm_num) (by norm_num) (by norm_num) s; simpa [p00] using h
  have hp10_cos : ∀ s, p10 s = (4 + 2 * (Real.cos (s * x) - Real.cos (s * (x + y)) - Real.cos (s * (x + y + w)) - Real.cos (s * y) - Real.cos (s * (y + w)) + Real.cos (s * w))) / 16 := fun s => by
    have h := hnorm_sum4 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) s; have heq : z s 0 + ((1 : ℝ) : ℂ) * z s 1 + ((-1 : ℝ) : ℂ) * z s 2 + ((-1 : ℝ) : ℂ) * z s 3 = z s 0 + z s 1 - z s 2 - z s 3 := (by push_cast; ring); rw [heq] at h; dsimp [p10]; rw [h]; ring
  have hp01_cos : ∀ s, p01 s = (4 + 2 * (-Real.cos (s * x) + Real.cos (s * (x + y)) - Real.cos (s * (x + y + w)) - Real.cos (s * y) + Real.cos (s * (y + w)) - Real.cos (s * w))) / 16 := fun s => by
    have h := hnorm_sum4 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) s; have heq : z s 0 + ((-1 : ℝ) : ℂ) * z s 1 + ((1 : ℝ) : ℂ) * z s 2 + ((-1 : ℝ) : ℂ) * z s 3 = z s 0 - z s 1 + z s 2 - z s 3 := (by push_cast; ring); rw [heq] at h; dsimp [p01]; rw [h]; ring
  have hp11_cos : ∀ s, p11 s = (4 + 2 * (-Real.cos (s * x) - Real.cos (s * (x + y)) + Real.cos (s * (x + y + w)) + Real.cos (s * y) - Real.cos (s * (y + w)) - Real.cos (s * w))) / 16 := fun s => by
    have h := hnorm_sum4 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) s; have heq : z s 0 + ((-1 : ℝ) : ℂ) * z s 1 + ((-1 : ℝ) : ℂ) * z s 2 + ((1 : ℝ) : ℂ) * z s 3 = z s 0 - z s 1 - z s 2 + z s 3 := (by push_cast; ring); rw [heq] at h; dsimp [p11]; rw [h]; ring
  have htrig_cos : ∀ s : ℝ, 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c) = (Real.cos (s * (x + y + w)) + Real.cos (s * y) + Real.cos (s * (x + y)) + Real.cos (s * (y + w))) / 2 := fun s => by
    have h1 := Real.cos_add (s * a / 2) (s * b / 2); have h2 := Real.cos_sub (s * a / 2) (s * b / 2); have h3 := Real.cos_add (s * c) (s * a / 2 + s * b / 2); have h4 := Real.cos_sub (s * c) (s * a / 2 + s * b / 2)
    have h5 := Real.cos_add (s * c) (s * a / 2 - s * b / 2); have h6 := Real.cos_sub (s * c) (s * a / 2 - s * b / 2); rw [show s * c + (s * a / 2 + s * b / 2) = s * (x + y + w) by rw [hc_eq]; dsimp [a, b]; ring, h1] at h3
    rw [show s * c - (s * a / 2 + s * b / 2) = s * y by rw [hc_eq]; dsimp [a, b]; ring, h1] at h4
    rw [show s * c + (s * a / 2 - s * b / 2) = s * (x + y) by rw [hc_eq]; dsimp [a, b]; ring, h2] at h5
    rw [show s * c - (s * a / 2 - s * b / 2) = s * (y + w) by rw [hc_eq]; dsimp [a, b]; ring, h2] at h6
    linarith
  have htrig_sin : ∀ s : ℝ, 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c) = (Real.cos (s * (x + y)) + Real.cos (s * (y + w)) - Real.cos (s * (x + y + w)) - Real.cos (s * y)) / 2 := fun s => by
    have h1 := Real.cos_add (s * a / 2) (s * b / 2); have h2 := Real.cos_sub (s * a / 2) (s * b / 2); have h3 := Real.cos_add (s * c) (s * a / 2 + s * b / 2); have h4 := Real.cos_sub (s * c) (s * a / 2 + s * b / 2)
    have h5 := Real.cos_add (s * c) (s * a / 2 - s * b / 2); have h6 := Real.cos_sub (s * c) (s * a / 2 - s * b / 2); rw [show s * c + (s * a / 2 + s * b / 2) = s * (x + y + w) by rw [hc_eq]; dsimp [a, b]; ring, h1] at h3
    rw [show s * c - (s * a / 2 + s * b / 2) = s * y by rw [hc_eq]; dsimp [a, b]; ring, h1] at h4
    rw [show s * c + (s * a / 2 - s * b / 2) = s * (x + y) by rw [hc_eq]; dsimp [a, b]; ring, h2] at h5
    rw [show s * c - (s * a / 2 - s * b / 2) = s * (y + w) by rw [hc_eq]; dsimp [a, b]; ring, h2] at h6
    linarith
  have hcos_sq : ∀ θ : ℝ, Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := fun θ => by have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
  have hsin_sq : ∀ θ : ℝ, Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := fun θ => by have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hp00_abc : ∀ s, 4 * p00 s = Real.cos (s * a / 2) ^ 2 + Real.cos (s * b / 2) ^ 2 + 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c) := fun s => by rw [hp00_cos, hcos_sq (s * a), hcos_sq (s * b), htrig_cos]; dsimp [a, b]; ring
  have hp10_abc : ∀ s, 4 * p10 s = Real.cos (s * a / 2) ^ 2 + Real.cos (s * b / 2) ^ 2 - 2 * Real.cos (s * a / 2) * Real.cos (s * b / 2) * Real.cos (s * c) := fun s => by rw [hp10_cos, hcos_sq (s * a), hcos_sq (s * b), htrig_cos]; dsimp [a, b]; ring
  have hp01_abc : ∀ s, 4 * p01 s = Real.sin (s * a / 2) ^ 2 + Real.sin (s * b / 2) ^ 2 + 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c) := fun s => by rw [hp01_cos, hsin_sq (s * a), hsin_sq (s * b), htrig_sin]; dsimp [a, b]; ring
  have hp11_abc : ∀ s, 4 * p11 s = Real.sin (s * a / 2) ^ 2 + Real.sin (s * b / 2) ^ 2 - 2 * Real.sin (s * a / 2) * Real.sin (s * b / 2) * Real.cos (s * c) := fun s => by rw [hp11_cos, hsin_sq (s * a), hsin_sq (s * b), htrig_sin]; dsimp [a, b]; ring
  have hsum_p : ∀ s, p00 s + p10 s + p01 s + p11 s = 1 := fun s => by rw [hp00_cos, hp10_cos, hp01_cos, hp11_cos]; ring
  have hdz_k : ∀ k : Fin 4, HasDerivAt (fun s : ℝ => z s k) (Complex.I * (![φ0, φ1, φ2, φ3] k : ℂ) * z 1 k) 1 := fun k => by
    have hexp_d : ∀ θ : ℝ, HasDerivAt (fun s : ℝ => expI (s * θ)) (Complex.I * (θ : ℂ) * expI (1 * θ)) 1 := fun θ => by
      unfold expI
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((s * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) 1 := by
        have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 1 := Complex.ofRealCLM.hasDerivAt; have hm := (hs.mul_const (θ : ℂ)).const_mul Complex.I
        have hfn : (fun s : ℝ => Complex.I * ((s * θ : ℝ) : ℂ)) = fun s : ℝ => Complex.I * ((s : ℂ) * (θ : ℂ)) := funext fun s => by push_cast; rfl
        rw [hfn]; simpa using hm
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
    fin_cases k <;> exact hexp_d _
  have hd_cos : ∀ d : ℝ, HasDerivAt (fun s : ℝ => Real.cos (s * d)) (-d * Real.sin d) 1 := fun d => by have h1 : HasDerivAt (fun s : ℝ => s * d) d 1 := (by simpa using (hasDerivAt_id' (1 : ℝ)).mul_const d); exact h1.cos.congr_deriv (by rw [one_mul]; ring)
  set d00 := (-x * Real.sin x - (x + y) * Real.sin (x + y) - (x + y + w) * Real.sin (x + y + w) - y * Real.sin y - (y + w) * Real.sin (y + w) - w * Real.sin w) / 8
  set d10 := (-x * Real.sin x + (x + y) * Real.sin (x + y) + (x + y + w) * Real.sin (x + y + w) + y * Real.sin y + (y + w) * Real.sin (y + w) - w * Real.sin w) / 8
  set d01 := (x * Real.sin x - (x + y) * Real.sin (x + y) + (x + y + w) * Real.sin (x + y + w) + y * Real.sin y - (y + w) * Real.sin (y + w) + w * Real.sin w) / 8
  set d11 := (x * Real.sin x + (x + y) * Real.sin (x + y) - (x + y + w) * Real.sin (x + y + w) - y * Real.sin y + (y + w) * Real.sin (y + w) + w * Real.sin w) / 8
  have hdp00 : HasDerivAt p00 d00 1 := by
    rw [show p00 = fun s => (4 + 2 * (Real.cos (s * x) + Real.cos (s * (x + y)) + Real.cos (s * (x + y + w)) + Real.cos (s * y) + Real.cos (s * (y + w)) + Real.cos (s * w))) / 16 from funext hp00_cos]
    exact ((((((((hd_cos x).fun_add (hd_cos (x + y))).fun_add (hd_cos (x + y + w))).fun_add (hd_cos y)).fun_add (hd_cos (y + w))).fun_add (hd_cos w)).const_mul 2).const_add 4 |>.div_const 16).congr_deriv (by dsimp [d00]; ring)
  have hdp10 : HasDerivAt p10 d10 1 := by
    rw [show p10 = fun s => (4 + 2 * (Real.cos (s * x) - Real.cos (s * (x + y)) - Real.cos (s * (x + y + w)) - Real.cos (s * y) - Real.cos (s * (y + w)) + Real.cos (s * w))) / 16 from funext hp10_cos]
    exact ((((((((hd_cos x).fun_sub (hd_cos (x + y))).fun_sub (hd_cos (x + y + w))).fun_sub (hd_cos y)).fun_sub (hd_cos (y + w))).fun_add (hd_cos w)).const_mul 2).const_add 4 |>.div_const 16).congr_deriv (by dsimp [d10]; ring)
  have hdp01 : HasDerivAt p01 d01 1 := by
    rw [show p01 = fun s => (4 + 2 * (-Real.cos (s * x) + Real.cos (s * (x + y)) - Real.cos (s * (x + y + w)) - Real.cos (s * y) + Real.cos (s * (y + w)) - Real.cos (s * w))) / 16 from funext hp01_cos]
    exact (((((((((hd_cos x).neg).fun_add (hd_cos (x + y))).fun_sub (hd_cos (x + y + w))).fun_sub (hd_cos y)).fun_add (hd_cos (y + w))).fun_sub (hd_cos w)).const_mul 2).const_add 4 |>.div_const 16).congr_deriv (by dsimp [d01]; ring)
  have hdp11 : HasDerivAt p11 d11 1 := by
    rw [show p11 = fun s => (4 + 2 * (-Real.cos (s * x) - Real.cos (s * (x + y)) + Real.cos (s * (x + y + w)) + Real.cos (s * y) - Real.cos (s * (y + w)) - Real.cos (s * w))) / 16 from funext hp11_cos]
    exact (((((((((hd_cos x).neg).fun_sub (hd_cos (x + y))).fun_add (hd_cos (x + y + w))).fun_add (hd_cos y)).fun_sub (hd_cos (y + w))).fun_sub (hd_cos w)).const_mul 2).const_add 4 |>.div_const 16).congr_deriv (by dsimp [d11]; ring)
  have hd_sum : d00 + d10 + d01 + d11 = 0 := (by dsimp [d00, d10, d01, d11]; ring)
  have hdH : HasDerivAt H (-(d00 * log (p00 1) + d10 * log (p10 1) + d01 * log (p01 1) + d11 * log (p11 1))) 1 := by
    have h1 := hasDerivAt_negMulLog_norm_sq (((((hdz_k 0).fun_add (hdz_k 1)).fun_add (hdz_k 2)).fun_add (hdz_k 3)).const_mul (4 : ℂ)⁻¹) hdp00; have h2 := hasDerivAt_negMulLog_norm_sq (((((hdz_k 0).fun_add (hdz_k 1)).fun_sub (hdz_k 2)).fun_sub (hdz_k 3)).const_mul (4 : ℂ)⁻¹) hdp10
    have h3 := hasDerivAt_negMulLog_norm_sq (((((hdz_k 0).fun_sub (hdz_k 1)).fun_add (hdz_k 2)).fun_sub (hdz_k 3)).const_mul (4 : ℂ)⁻¹) hdp01; have h4 := hasDerivAt_negMulLog_norm_sq (((((hdz_k 0).fun_sub (hdz_k 1)).fun_sub (hdz_k 2)).fun_add (hdz_k 3)).const_mul (4 : ℂ)⁻¹) hdp11
    exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by dsimp only [p00, p10, p01, p11]; linarith only [hd_sum])
  set a00 := 2 * p00 1 - d00; set a10 := 2 * p10 1 - d10; set a01 := 2 * p01 1 - d01; set a11 := 2 * p11 1 - d11; have ha_sum : a00 + a10 + a01 + a11 = 2 := (by dsimp [a00, a10, a01, a11]; linarith only [hsum_p 1, hd_sum])
  have h2H_sub : 2 * H 1 - deriv H 1 = a00 * (-log (p00 1)) + a10 * (-log (p10 1)) + a01 * (-log (p01 1)) + a11 * (-log (p11 1)) := (by rw [hdH.deriv]; dsimp [H, a00, a10, a01, a11, negMulLog]; ring)
  have ha00_D : 4 * a00 = 8 - (Dfn x + Dfn w + Dfn (x + y) + Dfn (y + w) + Dfn (x + y + w) + Dfn y) := (by dsimp [a00, d00, Dfn]; rw [hp00_cos 1]; simp only [one_mul]; ring)
  have ha10_D : 4 * a10 = (Dfn (x + y) - Dfn x) + (Dfn (y + w) - Dfn w) + Dfn (x + y + w) + Dfn y := (by dsimp [a10, d10, Dfn]; rw [hp10_cos 1]; simp only [one_mul]; ring)
  have ha01_D : 4 * a01 = Dfn x + Dfn w + (Dfn (x + y + w) + Dfn y - Dfn (x + y) - Dfn (y + w)) := (by dsimp [a01, d01, Dfn]; rw [hp01_cos 1]; simp only [one_mul]; ring)
  have ha11_D : 4 * a11 = Dfn x + Dfn w + Dfn (x + y) + Dfn (y + w) - Dfn (x + y + w) - Dfn y := (by dsimp [a11, d11, Dfn]; rw [hp11_cos 1]; simp only [one_mul]; ring)
  have hx_pi : x ≤ π := (by linarith only [hx0, hy0, hw0, hxyw]); have hy_pi : y ≤ π := (by linarith only [hx0, hy0, hw0, hxyw]); have hw_pi : w ≤ π := (by linarith only [hx0, hy0, hw0, hxyw]); have hxy0 : 0 ≤ x + y := (by linarith only [hx0, hy0])
  have hxy_pi : x + y ≤ π := (by linarith only [hw0, hxyw]); have hyw0 : 0 ≤ y + w := (by linarith only [hy0, hw0]); have hyw_pi : y + w ≤ π := (by linarith only [hx0, hxyw]); have hxyw0 : 0 ≤ x + y + w := (by linarith only [hx0, hy0, hw0])
  have ha00_nn : 0 ≤ a00 := by
    have hD_sum : Dfn x + Dfn w + Dfn (x + y) + Dfn (y + w) + Dfn (x + y + w) + Dfn y ≤ 8 := by
      have h1 := Dfn_le_linear hx0 hx_pi; have h2 := Dfn_le_linear hw0 hw_pi; have h3 := Dfn_le_linear hxy0 hxy_pi; have h4 := Dfn_le_linear hyw0 hyw_pi; have h5 := Dfn_le_linear hxyw0 hxyw; have h6 := Dfn_le_linear hy0 hy_pi
      have hlin : (2 / π) * (3 * (x + y + w) + y) ≤ 8 := by
        have hpi := Real.pi_pos; have h4' : 3 * (x + y + w) + y ≤ 4 * π := (by linarith only [hxyw, hy_pi]); have hm := mul_le_mul_of_nonneg_left h4' (by positivity : 0 ≤ 2 / π); have heq : 2 / π * (4 * π) = 8 := (by field_simp [hpi.ne']; ring); linarith only [hm, heq]
      linarith only [h1, h2, h3, h4, h5, h6, hlin]
    linarith only [ha00_D, hD_sum]
  have ha10_nn : 0 ≤ a10 := by
    have h1 := Dfn_monoOn ⟨hx0, hx_pi⟩ ⟨hxy0, hxy_pi⟩ (by linarith only [hy0] : x ≤ x + y); have h2 := Dfn_monoOn ⟨hw0, hw_pi⟩ ⟨hyw0, hyw_pi⟩ (by linarith only [hy0] : w ≤ y + w); have h3 := Dfn_nonneg hxyw0 hxyw; have h4 := Dfn_nonneg hy0 hy_pi
    linarith only [ha10_D, h1, h2, h3, h4]
  have ha01_nn : 0 ≤ a01 := (by have h1 := Dfn_nonneg hx0 hx_pi; have h2 := Dfn_nonneg hw0 hw_pi; have h3 := Dfn_supermod hx0 hy0 hw0 hxyw; linarith only [ha01_D, h1, h2, h3])
  have ha1011_nn : 0 ≤ a10 + a11 := (by have h1 := Dfn_nonneg hxy0 hxy_pi; have h2 := Dfn_nonneg hyw0 hyw_pi; linarith only [ha10_D, ha11_D, h1, h2])
  have ha0111_nn : 0 ≤ a01 + a11 := (by have h1 := Dfn_nonneg hx0 hx_pi; have h2 := Dfn_nonneg hw0 hw_pi; linarith only [ha01_D, ha11_D, h1, h2])
  have hp00_nn : ∀ t, 0 ≤ p00 t := fun _ => sq_nonneg _; have hp10_nn : ∀ t, 0 ≤ p10 t := fun _ => sq_nonneg _; have hp01_nn : ∀ t, 0 ≤ p01 t := fun _ => sq_nonneg _; have hp11_nn : ∀ t, 0 ≤ p11 t := fun _ => sq_nonneg _
  suffices hgoal : 0 ≤ 2 * H 1 - deriv H 1 by linarith only [hgoal]
  rw [h2H_sub]
  rcases le_total (π / 2) c with hc_ge | hc_le
  · exact omega2_case_ge hx0 hw0 hx_pi hw_pi hc_ge hc_le_pi hp00_nn hp10_nn hp01_nn hp11_nn
      hdp00 hdp10 hdp01 hdp11 hp00_abc hp10_abc hp01_abc hp11_abc (hsum_p 1) hd_sum
      (by dsimp [d01, d11, a, b]; ring) ha00_nn
  · exact omega2_case_le hx0 hw0 hc_lb hc_le hp00_nn hp10_nn hp01_nn hp11_nn
      hdp10 hdp01 hdp11 hp00_abc hp10_abc hp01_abc hp11_abc (hsum_p 1) hd_sum
      ha10_nn ha01_nn ha1011_nn ha0111_nn
private lemma walsh4_perm_inv (F : ℝ → ℝ) (z : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    let q (a b c d : ℂ) := F (‖(4 : ℂ)⁻¹ * (a + b + c + d)‖ ^ 2) + F (‖(4 : ℂ)⁻¹ * (a + b - c - d)‖ ^ 2) + F (‖(4 : ℂ)⁻¹ * (a - b + c - d)‖ ^ 2) + F (‖(4 : ℂ)⁻¹ * (a - b - c + d)‖ ^ 2)
    q (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3)) = q (z 0) (z 1) (z 2) (z 3) := by
  intro q
  set S : ℂ := ∑ i : Fin 4, z i; have hS_eq : z (σ 0) + z (σ 1) + z (σ 2) + z (σ 3) = S := (by dsimp [S]; rw [← Equiv.sum_comp σ z, Fin.sum_univ_four]); have hS0 : z 0 + z 1 + z 2 + z 3 = S := (by dsimp [S]; rw [Fin.sum_univ_four])
  let P (i j : Fin 4) : ℝ := F (‖(4 : ℂ)⁻¹ * (2 * (z i + z j) - S)‖ ^ 2)
  have hP_symm : ∀ i j : Fin 4, P i j = P j i := fun i j => by dsimp [P]; rw [add_comm (z i)]
  have hP_comp : ∀ i j k l : Fin 4, z i + z j + z k + z l = S → P i j = P k l := fun i j k l h => by dsimp [P]; congr 2; have hneg : (4 : ℂ)⁻¹ * (2 * (z i + z j) - S) = -((4 : ℂ)⁻¹ * (2 * (z k + z l) - S)) := (by rw [← h]; ring); rw [hneg, norm_neg]
  have hq_P : ∀ w : Equiv.Perm (Fin 4), q (z (w 0)) (z (w 1)) (z (w 2)) (z (w 3)) = F (‖(4 : ℂ)⁻¹ * S‖ ^ 2) + ∑ j ∈ Finset.univ.erase (w 0), P (w 0) j := fun w => by
    have hSw : z (w 0) + z (w 1) + z (w 2) + z (w 3) = S := (by dsimp [S]; rw [← Equiv.sum_comp w z, Fin.sum_univ_four]); have h1 : z (w 0) + z (w 1) - z (w 2) - z (w 3) = 2 * (z (w 0) + z (w 1)) - S := (by rw [← hSw]; ring)
    have h2 : z (w 0) - z (w 1) + z (w 2) - z (w 3) = 2 * (z (w 0) + z (w 2)) - S := (by rw [← hSw]; ring); have h3 : z (w 0) - z (w 1) - z (w 2) + z (w 3) = 2 * (z (w 0) + z (w 3)) - S := (by rw [← hSw]; ring); dsimp [q]; rw [hSw, h1, h2, h3, add_assoc, add_assoc]; congr 1
    have hsum : ∑ j ∈ Finset.univ.erase (w 0), P (w 0) j = ∑ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, P (w 0) (w i) := by
      symm; refine Finset.sum_bij (fun i _ => w i) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (w.injective h), Finset.mem_univ _⟩
      · intro i1 _ i2 _ h; exact w.injective h
      · intro j hj; refine ⟨w.symm j, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by rw [← h, w.apply_symm_apply]), Finset.mem_univ _⟩, w.apply_symm_apply j⟩
    rw [hsum]; have her : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := (by decide); rw [her]; simp [P]
  rw [hq_P σ]; have h0 := hq_P (Equiv.refl (Fin 4)); simp only [Equiv.refl_apply] at h0; rw [h0]; congr 1; have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := (by decide); have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := (by decide)
  have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := (by decide); have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := (by decide); have hp12 : P 1 2 = P 0 3 := hP_comp 1 2 0 3 (by rw [← hS0]; ring)
  have hp13 : P 1 3 = P 0 2 := hP_comp 1 3 0 2 (by rw [← hS0]; ring); have hp23 : P 2 3 = P 0 1 := hP_comp 2 3 0 1 (by rw [← hS0]; ring)
  have hcases : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 ∨ σ 0 = 3 := by
    have : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by fin_cases k <;> simp
    exact this (σ 0)
  rcases hcases with h | h | h | h
  · rw [h]
  · rw [h, he1, he0]; simp [hP_symm 1 0, hp12, hp13]; ring
  · rw [h, he2, he0]; simp [hP_symm 2 0, hP_symm 2 1, hp12, hp23]; ring
  · rw [h, he3, he0]; simp [hP_symm 3 0, hP_symm 3 1, hP_symm 3 2, hp13, hp23]; ring
private theorem thm3_omega2_flow (φ : (Fin 2 → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ π) :
    let W s := ∑ U : Finset (Fin 2), negMulLog (‖(4 : ℂ)⁻¹ * ∑ x : Fin 2 → Bool, expI (s * φ x) * ↑(∏ i ∈ U, sgn (x i))‖ ^ 2)
    deriv W 1 ≤ 2 * W 1 := by
  intro W
  let b4 : Fin 4 ≃ (Fin 2 → Bool) :=
    { toFun := ![ ![false, false], ![false, true], ![true, false], ![true, true] ]
      invFun := fun x => match x 0, x 1 with | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 3
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun x => by ext i; fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] }
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (φ ∘ b4)
  have hmono : Monotone ((φ ∘ b4) ∘ σ) := Tuple.monotone_sort (φ ∘ b4); set u0 := φ (b4 (σ 0))
  let ψ : Fin 4 → ℝ := fun k => φ (b4 (σ k)) - u0
  have hψ0 : ψ 0 = 0 := sub_self u0; have hψ01 : ψ 0 ≤ ψ 1 := sub_le_sub_right (hmono (by decide : (0 : Fin 4) ≤ 1)) u0; have hψ12 : ψ 1 ≤ ψ 2 := sub_le_sub_right (hmono (by decide : (1 : Fin 4) ≤ 2)) u0
  have hψ23 : ψ 2 ≤ ψ 3 := sub_le_sub_right (hmono (by decide : (2 : Fin 4) ≤ 3)) u0; have hψ3 : ψ 3 ≤ π := (by dsimp [ψ, u0]; linarith [(hφ (b4 (σ 0))).1, (hφ (b4 (σ 3))).2])
  have hW_eq : W = fun s =>
      let z : Fin 4 → ℂ := ![expI (s * ψ 0), expI (s * ψ 1), expI (s * ψ 2), expI (s * ψ 3)]
      negMulLog (‖(4 : ℂ)⁻¹ * (z 0 + z 1 + z 2 + z 3)‖ ^ 2) +
      negMulLog (‖(4 : ℂ)⁻¹ * (z 0 + z 1 - z 2 - z 3)‖ ^ 2) +
      negMulLog (‖(4 : ℂ)⁻¹ * (z 0 - z 1 + z 2 - z 3)‖ ^ 2) +
      negMulLog (‖(4 : ℂ)⁻¹ * (z 0 - z 1 - z 2 + z 3)‖ ^ 2) := funext fun s => by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := (by decide)
    have hsum_b4 : ∀ U : Finset (Fin 2), ∑ x : Fin 2 → Bool, expI (s * φ x) * ↑(∏ i ∈ U, sgn (x i)) = ∑ k : Fin 4, expI (s * φ (b4 k)) * ↑(∏ i ∈ U, sgn (b4 k i)) := fun U => (Equiv.sum_comp b4 _).symm; dsimp only [W]; rw [huniv]; simp_rw [hsum_b4]
    have h4 : ∀ f : Finset (Fin 2) → ℝ, ∑ U ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))), f U = f ∅ + f {0} + f {1} + f {0, 1} := fun f => by rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [h4]; simp_rw [Fin.sum_univ_four]; have hc_emp : ∀ k : Fin 4, (↑(∏ i ∈ (∅ : Finset (Fin 2)), sgn (b4 k i)) : ℂ) = 1 := fun _ => by simp
    have hc0 : (↑(∏ i ∈ ({0} : Finset (Fin 2)), sgn (b4 0 i)) : ℂ) = 1 ∧ (↑(∏ i ∈ ({0} : Finset (Fin 2)), sgn (b4 1 i)) : ℂ) = 1 ∧ (↑(∏ i ∈ ({0} : Finset (Fin 2)), sgn (b4 2 i)) : ℂ) = -1 ∧ (↑(∏ i ∈ ({0} : Finset (Fin 2)), sgn (b4 3 i)) : ℂ) = -1 := (by simp [b4, sgn])
    have hc1 : (↑(∏ i ∈ ({1} : Finset (Fin 2)), sgn (b4 0 i)) : ℂ) = 1 ∧ (↑(∏ i ∈ ({1} : Finset (Fin 2)), sgn (b4 1 i)) : ℂ) = -1 ∧ (↑(∏ i ∈ ({1} : Finset (Fin 2)), sgn (b4 2 i)) : ℂ) = 1 ∧ (↑(∏ i ∈ ({1} : Finset (Fin 2)), sgn (b4 3 i)) : ℂ) = -1 := (by simp [b4, sgn])
    have hc01 : (↑(∏ i ∈ ({0, 1} : Finset (Fin 2)), sgn (b4 0 i)) : ℂ) = 1 ∧ (↑(∏ i ∈ ({0, 1} : Finset (Fin 2)), sgn (b4 1 i)) : ℂ) = -1 ∧ (↑(∏ i ∈ ({0, 1} : Finset (Fin 2)), sgn (b4 2 i)) : ℂ) = -1 ∧ (↑(∏ i ∈ ({0, 1} : Finset (Fin 2)), sgn (b4 3 i)) : ℂ) = 1 := (by simp [b4, sgn])
    simp only [hc_emp, hc0, hc1, hc01, mul_one, mul_neg, ← sub_eq_add_neg]
    let z0 : Fin 4 → ℂ := fun k => expI (s * (φ (b4 k) - u0))
    have hshift : ∀ k : Fin 4, expI (s * φ (b4 k)) = expI (s * u0) * z0 k := fun k => by dsimp [z0]; rw [← expI_add]; congr 1; ring
    have hnorm_e : ‖expI (s * u0)‖ = 1 := (by unfold expI; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]); have hnorm_sc : ∀ w : ℂ, ‖(4 : ℂ)⁻¹ * (expI (s * u0) * w)‖ = ‖(4 : ℂ)⁻¹ * w‖ := fun w => by rw [← mul_assoc, mul_comm ((4 : ℂ)⁻¹), mul_assoc, norm_mul, hnorm_e, one_mul]
    simp_rw [hshift]; have hf1 : expI (s * u0) * z0 0 + expI (s * u0) * z0 1 + expI (s * u0) * z0 2 + expI (s * u0) * z0 3 = expI (s * u0) * (z0 0 + z0 1 + z0 2 + z0 3) := (by ring)
    have hf2 : expI (s * u0) * z0 0 + expI (s * u0) * z0 1 - expI (s * u0) * z0 2 - expI (s * u0) * z0 3 = expI (s * u0) * (z0 0 + z0 1 - z0 2 - z0 3) := (by ring)
    have hf3 : expI (s * u0) * z0 0 - expI (s * u0) * z0 1 + expI (s * u0) * z0 2 - expI (s * u0) * z0 3 = expI (s * u0) * (z0 0 - z0 1 + z0 2 - z0 3) := (by ring)
    have hf4 : expI (s * u0) * z0 0 - expI (s * u0) * z0 1 - expI (s * u0) * z0 2 + expI (s * u0) * z0 3 = expI (s * u0) * (z0 0 - z0 1 - z0 2 + z0 3) := (by ring); rw [hf1, hf2, hf3, hf4, hnorm_sc, hnorm_sc, hnorm_sc, hnorm_sc]; exact (walsh4_perm_inv negMulLog z0 σ).symm
  rw [hW_eq]; exact omega2_sorted_flow hψ0 hψ01 hψ12 hψ23 hψ3
/-! ### Part 4: Theorem 4 (`P68-2B(3)` + `P68-2A(3)` + `P68-1A` — Variance-Sparsity FEI, 2-Parity Identity, & Block-Residual Identities) -/
private lemma jensen_ent_card {α : Type*} (S : Finset α) (p : α → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x)
    (hV : 0 < ∑ x ∈ S, p x) :
    0 < S.card ∧ ∑ x ∈ S, negMulLog (p x) ≤ (∑ x ∈ S, p x) * log (S.card : ℝ) + negMulLog (∑ x ∈ S, p x) := by
  set V := ∑ x ∈ S, p x
  have hcard_pos : 0 < S.card := by
    by_contra h; push Not at h; have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    dsimp [V] at hV; rw [hS, Finset.sum_empty] at hV; exact lt_irrefl 0 hV
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  refine ⟨hcard_pos, ?_⟩
  have hpt : ∀ x ∈ S, negMulLog (p x) - p x * log (S.card : ℝ) + p x * log V ≤ V / (S.card : ℝ) - p x := fun x hx => by
    rcases (hp x hx).eq_or_lt with h0 | hpx
    · rw [← h0]; simp only [negMulLog_zero, zero_mul, sub_zero, add_zero]; exact div_nonneg hV.le hS_pos.le
    · have hlog := log_le_sub_one_of_pos (div_pos hV (mul_pos hS_pos hpx))
      rw [log_div hV.ne' (mul_pos hS_pos hpx).ne', log_mul hS_pos.ne' hpx.ne'] at hlog; have hm := mul_le_mul_of_nonneg_left hlog hpx.le; have hsimp : p x * (V / ((S.card : ℝ) * p x) - 1) = V / (S.card : ℝ) - p x := (by field_simp [hpx.ne', hS_pos.ne'])
      unfold negMulLog; linarith
  have hsum := Finset.sum_le_sum hpt; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum; have hcancel : (S.card : ℝ) * (V / (S.card : ℝ)) = V := mul_div_cancel₀ V hS_pos.ne'
  rw [hcancel, sub_self] at hsum; dsimp [V] at hsum; unfold negMulLog at hsum ⊢; linarith
private theorem thm4_var_entropy_sparsity {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let s := sgn ∘ f; let V := 1 - fh s ∅ ^ 2; let I := ∑ i : Fin n, infC s i
    h2 V ≤ 2 * log 2 * I ∧ entF s ≤ V * log ((#{U : Finset (Fin n) | fh s U ≠ 0} : ℝ) - 1) + 2 * log 2 * I := by
  intro s V I
  have hsum_sq : ∑ U : Finset (Fin n), fh s U ^ 2 = 1 := (by rw [parseval]; simp [s, sgn_sq, avg_const])
  have hfh_le : |fh s ∅| ≤ 1 := (by have hsq : fh s ∅ ^ 2 ≤ 1 := (by rw [← hsum_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅)); exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  set μ := (1 - |fh s ∅|) / 2; have hμ0 : 0 ≤ μ := (by dsimp [μ]; linarith); have hμ_half : μ ≤ 1 / 2 := (by dsimp [μ]; linarith [abs_nonneg (fh s ∅)])
  have hV_eq : V = 4 * μ * (1 - μ) := (by have hab : fh s ∅ ^ 2 = |fh s ∅| ^ 2 := (sq_abs _).symm; dsimp [V, μ] at hab ⊢; nlinarith)
  have hV0 : 0 ≤ V := (by rw [hV_eq]; nlinarith); have hV1 : V ≤ 1 := (by rw [hV_eq]; nlinarith [sq_nonneg (2 * μ - 1)]); have hharp : 4 * negMulLog μ ≤ 2 * log 2 * I := (by linarith [harper_bias f])
  have hh2_le_4L : h2 V ≤ 4 * negMulLog μ := by
    rcases hμ0.eq_or_lt with h0 | hμ_pos
    · have hV0' : V = 0 := by rw [hV_eq, ← h0]; ring
      rw [hV0', ← h0]; simp [h2, negMulLog]
    · by_cases hμ4 : μ ≤ 1 / 4
      · have hV_le : V ≤ 4 * μ := by rw [hV_eq]; nlinarith
        have hV_pos : 0 < V := (by rw [hV_eq]; nlinarith)
        have hnml_1mV : negMulLog (1 - V) ≤ V := by
          rcases (show 0 ≤ 1 - V by linarith).eq_or_lt with h1 | h1p
          · rw [← h1, negMulLog_zero]; exact hV0
          · have h := log_le_sub_one_of_pos (one_div_pos.mpr h1p)
            rw [one_div, log_inv] at h; have hm := mul_le_mul_of_nonneg_left h h1p.le; have hsimp : (1 - V) * ((1 - V)⁻¹ - 1) = V := (by field_simp [h1p.ne']; ring); unfold negMulLog; linarith
        have hmono : MonotoneOn (fun t : ℝ => negMulLog t + t) (Set.Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
          · have hfn : (fun t : ℝ => negMulLog t + t) = fun t => -(t * log t) + t := funext fun _ => by unfold negMulLog; ring
            rw [hfn]; exact (continuous_mul_log.neg.add continuous_id).continuousOn
          · intro t ht; rw [interior_Icc] at ht
            have hfn : (fun u : ℝ => negMulLog u + u) = fun u => -(u * log u) + u := funext fun _ => by unfold negMulLog; ring
            rw [hfn]; exact ((((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.1.ne')).neg).fun_add (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
          · intro t ht; rw [interior_Icc] at ht
            have hd : HasDerivAt (fun u : ℝ => negMulLog u + u) (-log t) t := by
              have hfn : (fun u : ℝ => negMulLog u + u) = fun u => -(u * log u) + u := funext fun _ => by unfold negMulLog; ring
              rw [hfn]; exact ((((hasDerivAt_id' t).fun_mul (hasDerivAt_log ht.1.ne')).neg).fun_add (hasDerivAt_id' t)).congr_deriv (by field_simp [ht.1.ne']; ring)
            rw [hd.deriv]; exact neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le)
        have hstep := hmono ⟨hV0, hV1⟩ ⟨by linarith, by linarith⟩ hV_le
        have h4μ : negMulLog (4 * μ) + 4 * μ = 4 * negMulLog μ + 4 * μ * (1 - 2 * log 2) := (by unfold negMulLog; rw [log_mul (by norm_num) hμ_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring)
        have hlog2_gt : (1 : ℝ) < 2 * log 2 := (by linarith [log_two_gt_d9]); unfold h2; linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * μ) (by linarith : 1 - 2 * log 2 ≤ 0)]
      · push Not at hμ4
        have hh2_le_log2 : h2 V ≤ log 2 := by
          have h := jensen_ent_card (Finset.univ : Finset Bool) (fun b => if b then V else 1 - V) (fun b _ => by cases b <;> simp [hV0, sub_nonneg.mpr hV1]) (by simp)
          have hsum_b : ∑ b : Bool, (if b then V else 1 - V) = 1 := (by simp); have hL_b : ∑ b : Bool, negMulLog (if b then V else 1 - V) = h2 V := (by simp [h2]); have hcard2 : ((Finset.univ : Finset Bool).card : ℝ) = 2 := (by norm_num)
          rw [hsum_b, hL_b, hcard2, negMulLog_one, one_mul, add_zero] at h; exact h.2
        have h4L_ge : log 2 ≤ 4 * negMulLog μ := by
          have hlog_ge : log 2 ≤ -log μ := (by have hinv : (2 : ℝ) ≤ μ⁻¹ := (le_inv_comm₀ hμ_pos (by norm_num : (0 : ℝ) < 2)).mp (by linarith); have := log_le_log (by norm_num) hinv; rwa [log_inv] at this); unfold negMulLog
          calc log 2 = 4 * (1 / 4) * log 2 := by ring
            _ ≤ 4 * μ * (-log μ) := mul_le_mul (by linarith) hlog_ge (log_pos one_lt_two).le (by positivity)
            _ = 4 * (-μ * log μ) := by ring
        linarith
  have hh2_final : h2 V ≤ 2 * log 2 * I := hh2_le_4L.trans hharp
  refine ⟨hh2_final, ?_⟩
  set supp := Finset.univ.filter fun U : Finset (Fin n) => fh s U ≠ 0
  have hent_supp : entF s = ∑ U ∈ supp, negMulLog (fh s U ^ 2) := by
    unfold entF; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => fh s U ≠ 0)]; have hz : ∑ U with ¬ fh s U ≠ 0, negMulLog (fh s U ^ 2) = 0 := Finset.sum_eq_zero fun U hU => by have := not_not.mp (Finset.mem_filter.mp hU).2; simp [this]
    rw [hz, add_zero]
  have hsum_supp : ∑ U ∈ supp, fh s U ^ 2 = 1 := by
    rw [← hsum_sq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => fh s U ≠ 0)]; have hz : ∑ U with ¬ fh s U ≠ 0, fh s U ^ 2 = 0 := Finset.sum_eq_zero fun U hU => by have := not_not.mp (Finset.mem_filter.mp hU).2; simp [this]
    rw [hz, add_zero]
  have hV_le_I : V ≤ I := by
    have hI_card : I = ∑ U : Finset (Fin n), (U.card : ℝ) * fh s U ^ 2 := sum_infC_eq_card s
    have hV_sum : V = ∑ U ∈ Finset.univ.erase ∅, fh s U ^ 2 := (by have h := Finset.add_sum_erase Finset.univ (fun U : Finset (Fin n) => fh s U ^ 2) (Finset.mem_univ ∅); rw [hsum_sq] at h; dsimp [V]; linarith)
    rw [hI_card, hV_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun U hU => ?_
    have h1 : (1 : ℝ) ≤ (U.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1)); nlinarith [sq_nonneg (fh s U)]
  by_cases h0 : fh s ∅ = 0
  · have hV_one : V = 1 := by dsimp [V]; rw [h0]; ring
    have hI_ge1 : 1 ≤ I := (by linarith); have hj := jensen_ent_card supp (fun U => fh s U ^ 2) (fun _ _ => sq_nonneg _) (by rw [hsum_supp]; exact zero_lt_one); rw [hsum_supp, one_mul, negMulLog_one, add_zero] at hj
    by_cases hc1 : supp.card = 1
    · rw [hent_supp]; rw [hc1, Nat.cast_one, log_one] at hj
      have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; rw [hV_one, hc1]; simp only [Nat.cast_one, sub_self, log_zero, mul_zero, zero_add]; linarith [hj.2, mul_nonneg (by linarith : 0 ≤ 2 * log 2) (by linarith : 0 ≤ I)]
    · have hc2 : 2 ≤ supp.card := by omega
      have hcm1_pos : (0 : ℝ) < (supp.card : ℝ) - 1 := (by have : (2 : ℝ) ≤ (supp.card : ℝ) := Nat.cast_le.mpr hc2; linarith)
      have hratio : (supp.card : ℝ) / ((supp.card : ℝ) - 1) ≤ 2 := (by rw [div_le_iff₀ hcm1_pos]; have : (2 : ℝ) ≤ (supp.card : ℝ) := Nat.cast_le.mpr hc2; linarith)
      have hlog_step : log (supp.card : ℝ) ≤ log ((supp.card : ℝ) - 1) + log 2 := (by have hdiv := log_le_log (div_pos (Nat.cast_pos.mpr hj.1) hcm1_pos) hratio; rw [log_div (Nat.cast_pos.mpr hj.1).ne' hcm1_pos.ne'] at hdiv; linarith)
      have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; rw [hent_supp, hV_one, one_mul]; nlinarith [hj.2]
  · have hmem0 : ∅ ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
    have hcard_er : ((supp.erase ∅).card : ℝ) = (supp.card : ℝ) - 1 := (by rw [Finset.card_erase_of_mem hmem0, Nat.cast_sub (Finset.card_pos.mpr ⟨∅, hmem0⟩)]; simp)
    have hsum_er : ∑ U ∈ supp.erase ∅, fh s U ^ 2 = V := (by have h := Finset.add_sum_erase supp (fun U : Finset (Fin n) => fh s U ^ 2) hmem0; rw [hsum_supp] at h; dsimp [V]; linarith)
    have hent_er : entF s = negMulLog (1 - V) + ∑ U ∈ supp.erase ∅, negMulLog (fh s U ^ 2) := (by rw [hent_supp, ← Finset.add_sum_erase supp _ hmem0]; congr 2; dsimp [V]; ring)
    rcases hV0.eq_or_lt with hVz | hVp
    · have hzero : ∀ U ∈ supp.erase ∅, fh s U ^ 2 = 0 := fun U hU => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (hsum_er.trans hVz.symm) U hU
      have hsumL0 : ∑ U ∈ supp.erase ∅, negMulLog (fh s U ^ 2) = 0 := Finset.sum_eq_zero fun U hU => by rw [hzero U hU, negMulLog_zero]
      rw [hent_er, ← hVz, sub_zero, negMulLog_one, hsumL0, add_zero, zero_mul, zero_add]; exact mul_nonneg (by linarith [log_pos one_lt_two]) (by linarith)
    · have hj := jensen_ent_card (supp.erase ∅) (fun U => fh s U ^ 2) (fun _ _ => sq_nonneg _) (by rwa [hsum_er])
      rw [hsum_er, hcard_er] at hj; rw [hent_er]; unfold h2 at hh2_final; linarith [hj.2]
private theorem thm4_two_par_inf {n : ℕ} (a : (Fin n → Bool) → ℝ) (i j : Fin n) (hij : i ≠ j) :
    let a_eq x := a (update x i (x j)); let a_ne x := a (update x i !(x j))
    (∑ k : Fin n, infC a k) - ((∑ k : Fin n, infC a_eq k) + ∑ k : Fin n, infC a_ne k) / 2 = 2 * ∑ U : Finset (Fin n) with i ∈ U ∧ j ∈ U, fh a U ^ 2 := by
  intro a_eq a_ne
  have hchi_upd : ∀ (S : Finset (Fin n)) (x : Fin n → Bool) (b : Bool), chi S (update x i (xor (x j) b)) = if i ∈ S then sgn b * chi (S ∆ {i, j}) x else chi S x := fun S x b => by
    by_cases hi : i ∈ S
    · rw [if_pos hi]; unfold chi; rw [← Finset.mul_prod_erase S _ hi, Function.update_self, sgn_xor]
      have hrest : ∏ k ∈ S.erase i, sgn (update x i (xor (x j) b) k) = ∏ k ∈ S.erase i, sgn (x k) := Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
      rw [hrest]
      have hprod_sd : sgn (x j) * ∏ k ∈ S.erase i, sgn (x k) = ∏ k ∈ S ∆ {i, j}, sgn (x k) := by
        by_cases hj : j ∈ S
        · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          have hsd : S ∆ {i, j} = (S.erase i).erase j := by ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [Finset.mem_symmDiff, hki, hkj, hi, hj, hij, hij.symm]
          rw [← Finset.mul_prod_erase (S.erase i) _ hj', ← mul_assoc, ← sq, sgn_sq, one_mul, hsd]
        · have hj' : j ∉ S.erase i := fun h => hj (Finset.mem_erase.mp h).2
          have hsd : S ∆ {i, j} = insert j (S.erase i) := by ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [Finset.mem_symmDiff, hki, hkj, hi, hj, hij, hij.symm]
          rw [hsd, Finset.prod_insert hj']
      rw [mul_comm (sgn (x j)), mul_assoc, hprod_sd]
    · rw [if_neg hi]; unfold chi; exact Finset.prod_congr rfl fun k hk => by simp [ne_of_mem_of_not_mem hk hi]
  have hfh_par : ∀ (b : Bool) (T : Finset (Fin n)), fh (fun x => a (update x i (xor (x j) b))) T = if i ∈ T then 0 else fh a T + sgn b * fh a (T ∆ {i, j}) := fun b T => by
    have hexp : ∀ x, a (update x i (xor (x j) b)) * chi T x = ∑ S : Finset (Fin n), fh a S * ((if i ∈ S then sgn b * chi (S ∆ {i, j}) x else chi S x) * chi T x) := fun x => by
      conv_lhs => rw [fourier_inversion a (update x i (xor (x j) b))]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by rw [hchi_upd S x b]; ring
    change avg (fun x => a (update x i (xor (x j) b)) * chi T x) = _; simp_rw [hexp]; rw [avg_sum]
    have hS : ∀ S : Finset (Fin n), avg (fun x => fh a S * ((if i ∈ S then sgn b * chi (S ∆ {i, j}) x else chi S x) * chi T x)) = if i ∈ S then (if S ∆ {i, j} = T then sgn b * fh a S else 0) else (if S = T then fh a S else 0) := fun S => by
      by_cases hiS : i ∈ S
      · rw [if_pos hiS]; simp_rw [if_pos hiS]
        have h1 : (fun x => fh a S * (sgn b * chi (S ∆ {i, j}) x * chi T x)) = fun x => (sgn b * fh a S) * (chi (S ∆ {i, j}) x * chi T x) := funext fun _ => by ring
        rw [h1, avg_const_mul, avg_chi_mul_chi]; split_ifs <;> ring
      · rw [if_neg hiS]; simp_rw [if_neg hiS]
        rw [avg_const_mul, avg_chi_mul_chi]; split_ifs <;> ring
    simp_rw [hS, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S)]
    have hpart1 : ∑ S with i ∈ S, (if i ∈ S then (if S ∆ {i, j} = T then sgn b * fh a S else 0) else (if S = T then fh a S else 0)) = if i ∈ T then 0 else sgn b * fh a (T ∆ {i, j}) := by
      rw [Finset.sum_congr rfl fun S hS => if_pos (Finset.mem_filter.mp hS).2]
      by_cases hiT : i ∈ T
      · rw [if_pos hiT]; refine Finset.sum_eq_zero fun S hS => ?_
        have hiS := (Finset.mem_filter.mp hS).2; have hne : S ∆ {i, j} ≠ T := fun h => by have := h ▸ hiT; simp [Finset.mem_symmDiff, hiS] at this
        rw [if_neg hne]
      · rw [if_neg hiT]
        have hmem : T ∆ {i, j} ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hiT]⟩
        rw [Finset.sum_eq_single (T ∆ {i, j})]
        · simp
        · intro S _ hne; rw [if_neg fun h => hne (by have := congrArg (· ∆ {i, j}) h; simpa using this)]
        · intro hn; exact (hn hmem).elim
    have hpart2 : ∑ S with i ∉ S, (if i ∈ S then (if S ∆ {i, j} = T then sgn b * fh a S else 0) else (if S = T then fh a S else 0)) = if i ∈ T then 0 else fh a T := by
      rw [Finset.sum_congr rfl fun S hS => if_neg (Finset.mem_filter.mp hS).2]
      by_cases hiT : i ∈ T
      · rw [if_pos hiT]; exact Finset.sum_eq_zero fun S hS => if_neg fun (h : S = T) => (Finset.mem_filter.mp hS).2 (h.symm ▸ hiT)
      · have hmem : T ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩
        rw [if_neg hiT, Finset.sum_ite_eq', if_pos hmem]
    rw [hpart1, hpart2]; by_cases hiT : i ∈ T <;> simp [hiT, add_comm]
  have ha_eq_fh : ∀ T, fh a_eq T = if i ∈ T then 0 else fh a T + fh a (T ∆ {i, j}) := fun T => by
    have heq : a_eq = fun x => a (update x i (xor (x j) false)) := funext fun x => by simp [a_eq]
    rw [heq, hfh_par false T]; simp [sgn]
  have ha_ne_fh : ∀ T, fh a_ne T = if i ∈ T then 0 else fh a T - fh a (T ∆ {i, j}) := fun T => by
    have heq : a_ne = fun x => a (update x i (xor (x j) true)) := funext fun x => by simp [a_ne]
    rw [heq, hfh_par true T]; simp [sgn]; split_ifs <;> ring
  rw [sum_infC_eq_card a, sum_infC_eq_card a_eq, sum_infC_eq_card a_ne]
  have hrhs_par : (∑ T : Finset (Fin n), (T.card : ℝ) * fh a_eq T ^ 2 + ∑ T : Finset (Fin n), (T.card : ℝ) * fh a_ne T ^ 2) / 2 = ∑ T with i ∉ T, (T.card : ℝ) * (fh a T ^ 2 + fh a (T ∆ {i, j}) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [ha_eq_fh T, ha_ne_fh T]; by_cases hiT : i ∈ T <;> simp [hiT]; ring
  have hlhs_split : ∑ S : Finset (Fin n), (S.card : ℝ) * fh a S ^ 2 = ∑ T with i ∉ T, ((T.card : ℝ) * fh a T ^ 2 + ((T ∆ {i, j}).card : ℝ) * fh a (T ∆ {i, j}) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S), Finset.sum_add_distrib]; congr 1; simp only [not_not]
    refine Finset.sum_bij (fun S _ => S ∆ {i, j}) ?_ ?_ ?_ ?_
    · intro S hS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hS).2]⟩
    · intro S1 _ S2 _ h; have := congrArg (· ∆ {i, j}) h; simpa using this
    · intro T hT; exact ⟨T ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, (Finset.mem_filter.mp hT).2]⟩, by simp⟩
    · intro S _; simp
  rw [hrhs_par, hlhs_split, ← Finset.sum_sub_distrib]
  have hdiff : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T), ((T.card : ℝ) * fh a T ^ 2 + ((T ∆ {i, j}).card : ℝ) * fh a (T ∆ {i, j}) ^ 2) - (T.card : ℝ) * (fh a T ^ 2 + fh a (T ∆ {i, j}) ^ 2) = if j ∉ T then 2 * fh a (T ∆ {i, j}) ^ 2 else 0 := fun T hT => by
    have hiT := (Finset.mem_filter.mp hT).2
    by_cases hjT : j ∈ T
    · rw [if_neg (not_not.mpr hjT)]
      have hcard : (T ∆ {i, j}).card = T.card := by
        have hsd : T ∆ {i, j} = insert i (T.erase j) := by ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [Finset.mem_symmDiff, hki, hkj, hiT, hjT, hij, hij.symm]
        rw [hsd, Finset.card_insert_of_notMem (fun h => hiT (Finset.mem_erase.mp h).2), Finset.card_erase_of_mem hjT, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hjT⟩)]
      rw [hcard]; ring
    · rw [if_pos hjT]
      have hcard : ((T ∆ {i, j}).card : ℝ) = (T.card : ℝ) + 2 := by
        have hsd : T ∆ {i, j} = insert i (insert j T) := by ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [Finset.mem_symmDiff, hki, hkj, hiT, hjT, hij, hij.symm]
        rw [hsd, Finset.card_insert_of_notMem (by simp [hiT, hij]), Finset.card_insert_of_notMem hjT]; push_cast; ring
      rw [hcard]; ring
  rw [Finset.sum_congr rfl hdiff, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => T ∆ {i, j}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hT', hjT⟩; have hiT := (Finset.mem_filter.mp hT').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hiT, hjT]⟩
  · intro T1 _ T2 _ h; have := congrArg (· ∆ {i, j}) h; simpa using this
  · intro U hU; rcases (Finset.mem_filter.mp hU).2 with ⟨hiU, hjU⟩
    refine ⟨U ∆ {i, j}, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hiU]⟩, by simp [Finset.mem_symmDiff, hjU]⟩, by simp⟩
private lemma h2_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) h2 := by
  have hd1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h2 (log (1 - q) - log q) q := fun q hq => by
    have hfn : h2 = fun t => -(t * log t + (1 - t) * log (1 - t)) := funext fun _ => by unfold h2 negMulLog; ring
    rw [hfn]; have h1 : HasDerivAt (fun t => t * log t) (log q + 1) q := ((hasDerivAt_id' q).fun_mul (hasDerivAt_log hq.1.ne')).congr_deriv (by field_simp [hq.1.ne'])
    have h2' : HasDerivAt (fun t => (1 - t) * log (1 - t)) (-(log (1 - q) + 1)) q := by
      have ha : HasDerivAt (fun t => 1 - t) (-1) q := (by simpa using (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id' q)); exact (ha.fun_mul (ha.log (by linarith [hq.2] : 1 - q ≠ 0))).congr_deriv (by field_simp [(by linarith [hq.2] : 1 - q ≠ 0)]; ring)
    exact (h1.fun_add h2').neg.congr_deriv (by ring)
  have hd2 : ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (deriv h2) (-(1 / (q - q ^ 2))) q := fun q hq => by
    have hev : deriv h2 =ᶠ[nhds q] fun t => log (1 - t) - log t := Filter.eventually_of_mem (Ioo_mem_nhds hq.1 hq.2) fun t ht => (hd1 t ht).deriv; have ha : HasDerivAt (fun t => 1 - t) (-1) q := (by simpa using (hasDerivAt_const q (1 : ℝ)).fun_sub (hasDerivAt_id' q))
    have hd : HasDerivAt (fun t => log (1 - t) - log t) (-(1 / (q - q ^ 2))) q := ((ha.log (by linarith [hq.2] : 1 - q ≠ 0)).fun_sub (hasDerivAt_log hq.1.ne')).congr_deriv (by field_simp [hq.1.ne', (by linarith [hq.2] : 1 - q ≠ 0)]; ring); exact hd.congr_of_eventuallyEq hev
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) ?_ (fun q hq => by rw [interior_Icc] at hq; exact (hd1 q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => by rw [interior_Icc] at hq; exact (hd2 q hq).differentiableAt.differentiableWithinAt) fun q hq => ?_
  · have hfn : h2 = fun t => -(t * log t + (1 - t) * log (1 - t)) := funext fun _ => by unfold h2 negMulLog; ring
    rw [hfn]; exact (continuous_mul_log.add (continuous_mul_log.comp (continuous_const.sub continuous_id))).neg.continuousOn
  · rw [interior_Icc] at hq; change deriv (deriv h2) q ≤ 0; rw [(hd2 q hq).deriv]
    exact neg_nonpos.mpr (div_nonneg zero_le_one (by nlinarith [hq.1, hq.2]))
private lemma maassen_uffink_cube : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), avg (fun x => g x ^ 2) = 1 → 0 ≤ entF g + avg (fun x => negMulLog (g x ^ 2)) := by
  intro n; induction n with
  | zero =>
    intro g hg1
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := (by ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0)
    have hfunS : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := (by ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty S); have hg_sq : g Fin.elim0 ^ 2 = 1 := (by unfold avg at hg1; rw [hfun] at hg1; simpa using hg1)
    have hfh0 : fh g ∅ ^ 2 = 1 := (by unfold fh avg; rw [hfun]; simp [chi, hg_sq]); unfold entF avg; rw [hfunS, hfun]; simp [hfh0, hg_sq]
  | succ n ih =>
    have ih_unnorm : ∀ (a : (Fin n → Bool) → ℝ), 2 * negMulLog (avg fun y => a y ^ 2) ≤ entF a + avg (fun y => negMulLog (a y ^ 2)) := fun a => by
      set A := avg fun y => a y ^ 2; have hA_nn : 0 ≤ A := avg_nonneg fun _ => sq_nonneg _
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · have ha0 : ∀ y, a y = 0 := fun y => by
          have h1 : ∑ z : Fin n → Bool, a z ^ 2 = 0 := by
            rcases mul_eq_zero.mp hA0.symm with h2 | h2
            · exfalso; exact absurd h2 (by positivity)
            · exact h2
          have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 y (Finset.mem_univ y); exact sq_eq_zero_iff.mp hsq
        have hfh0 : ∀ S, fh a S = 0 := fun S => by unfold fh avg; simp [ha0]
        simp [← hA0, entF, hfh0, ha0, avg]
      · let a' : (Fin n → Bool) → ℝ := fun y => a y / √A
        have ha'1 : avg (fun y => a' y ^ 2) = 1 := (by dsimp [a']; simp_rw [div_pow, sq_sqrt hA_pos.le, div_eq_inv_mul]; rw [avg_const_mul]; exact inv_mul_cancel₀ hA_pos.ne')
        have hfh_sc : ∀ S, fh a S ^ 2 = A * fh a' S ^ 2 := fun S => by
          have h1 : fh a S = √A * fh a' S := (by unfold fh; rw [← avg_const_mul]; refine congrArg avg (funext fun y => ?_); dsimp [a']; field_simp [(sqrt_pos.mpr hA_pos).ne']); rw [h1, mul_pow, sq_sqrt hA_pos.le]
        have hent_sc : entF a = A * entF a' + negMulLog A := (by unfold entF; simp_rw [hfh_sc, negMulLog_mul_pos hA_pos (sq_nonneg _)]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, parseval, ha'1, mul_one]; unfold negMulLog; ring)
        have havg_sc : avg (fun y => negMulLog (a y ^ 2)) = A * avg (fun y => negMulLog (a' y ^ 2)) + negMulLog A := by
          have hpt : ∀ y, negMulLog (a y ^ 2) = A * negMulLog (a' y ^ 2) - (A * log A) * a' y ^ 2 := fun y => by have h1 : a y ^ 2 = A * a' y ^ 2 := (by dsimp [a']; rw [div_pow, sq_sqrt hA_pos.le]; field_simp [hA_pos.ne']); rw [h1, negMulLog_mul_pos hA_pos (sq_nonneg _)]; ring
          simp_rw [hpt]; rw [avg_sub, avg_const_mul, avg_const_mul, ha'1, mul_one]; unfold negMulLog; ring
        rw [hent_sc, havg_sc]; have := ih a' ha'1; nlinarith
    intro g hg1
    let g0 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons true y)
    let a : (Fin n → Bool) → ℝ := fun y => (g0 y + g1 y) / 2
    let b : (Fin n → Bool) → ℝ := fun y => (g0 y - g1 y) / 2
    set A := avg fun y => a y ^ 2; set B := avg fun y => b y ^ 2
    have hAB : A + B = 1 := by
      have h1 : A + B = avg fun y => (g0 y ^ 2 + g1 y ^ 2) / 2 := (by dsimp [A, B]; rw [← avg_add]; exact congrArg avg (funext fun y => by dsimp [a, b]; ring))
      rw [h1, ← hg1, avg_cons]; rw [show avg (fun y => (g0 y ^ 2 + g1 y ^ 2) / 2) = (avg (fun y => g0 y ^ 2) + avg (fun y => g1 y ^ 2)) / 2 by
        rw [← avg_add]; unfold avg; rw [mul_div_assoc, ← Finset.sum_div]]
    have hent_split : entF g = entF a + entF b := by
      let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
        { toFun := fun ⟨c, T⟩ => if c then insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩) else T.map ⟨Fin.succ, Fin.succ_injective n⟩
          invFun := fun S => (0 ∈ S, S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h))
          left_inv := fun ⟨c, T⟩ => by ext <;> cases c <;> simp [Finset.mem_preimage]
          right_inv := fun S => by
            ext k; refine Fin.cases ?_ ?_ k
            · by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
            · intro j; by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0] <;> exact Finset.mem_preimage }
      unfold entF; rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      have hfalse : ∀ T : Finset (Fin n), fh g (e (false, T)) = fh a T := fun T => by
        unfold fh; rw [avg_cons]; have hc : ∀ (c : Bool) (y : Fin n → Bool), chi (e (false, T)) (Fin.cons c y) = chi T y := fun c y => by dsimp [e, chi]; rw [Finset.prod_map]; rfl
        simp_rw [hc]; rw [← avg_add]; unfold avg; rw [mul_div_assoc]; congr 1; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by dsimp [a, g0, g1]; ring
      have htrue : ∀ T : Finset (Fin n), fh g (e (true, T)) = fh b T := fun T => by
        unfold fh; rw [avg_cons]; have hc : ∀ (c : Bool) (y : Fin n → Bool), chi (e (true, T)) (Fin.cons c y) = sgn c * chi T y := fun c y => by dsimp [e, chi]; rw [Finset.prod_insert (by simp), Finset.prod_map]; rfl
        simp_rw [hc]; rw [← avg_add]; unfold avg; rw [mul_div_assoc]; congr 1; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by dsimp [b, g0, g1]; norm_num [sgn]; ring
      simp_rw [hfalse, htrue]
    have hpt_y : ∀ y : Fin n → Bool, (negMulLog (g0 y ^ 2) + negMulLog (g1 y ^ 2)) / 2 - negMulLog (a y ^ 2) - negMulLog (b y ^ 2) ≥ -2 * ((a y ^ 2 + b y ^ 2) * h2 (b y ^ 2 / (a y ^ 2 + b y ^ 2))) := fun y => by
      have hg0 : g0 y = a y + b y := (by dsimp [a, b]; ring); have hg1' : g1 y = a y - b y := (by dsimp [a, b]; ring); rw [hg0, hg1']; set r := a y ^ 2 + b y ^ 2
      by_cases hr0 : r = 0
      · have ha0 : a y = 0 := by nlinarith [sq_nonneg (a y), sq_nonneg (b y)]
        have hb0 : b y = 0 := (by nlinarith [sq_nonneg (a y), sq_nonneg (b y)]); simp [r, ha0, hb0, negMulLog]
      · have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
        set q := b y ^ 2 / r; have hq0 : 0 ≤ q := div_nonneg (sq_nonneg _) hr_pos.le; have hq1 : q ≤ 1 := (div_le_one hr_pos).mpr (by dsimp [r]; linarith [sq_nonneg (a y)]); have hpair := pair_ent_eq_gphi (a y) (b y)
        have hL_ab : negMulLog (a y ^ 2) + negMulLog (b y ^ 2) = r * h2 q + negMulLog r := by
          have ha_eq : a y ^ 2 = r * (1 - q) := (by dsimp [q]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hr_pos.ne']; dsimp [r]; ring); have hb_eq : b y ^ 2 = r * q := (by dsimp [q]; field_simp [hr_pos.ne'])
          rw [ha_eq, hb_eq, negMulLog_mul_pos hr_pos (by linarith), negMulLog_mul_pos hr_pos hq0]; unfold h2 negMulLog; ring
        have hgh := mul_le_mul_of_nonneg_left (gphi_le_h2 hq0 hq1) hr_pos.le; dsimp [r, q] at hpair hL_ab hgh ⊢; linarith
    have hjens : avg (fun y => (a y ^ 2 + b y ^ 2) * h2 (b y ^ 2 / (a y ^ 2 + b y ^ 2))) ≤ h2 B := by
      let w : (Fin n → Bool) → ℝ := fun y => (2 : ℝ)⁻¹ ^ n * (a y ^ 2 + b y ^ 2)
      let t : (Fin n → Bool) → ℝ := fun y => if a y ^ 2 + b y ^ 2 = 0 then 0 else b y ^ 2 / (a y ^ 2 + b y ^ 2)
      have hw_nn : ∀ y ∈ Finset.univ, 0 ≤ w y := fun y _ => by dsimp [w]; positivity
      have hw_sum : ∑ y : Fin n → Bool, w y = 1 := (by dsimp [w]; rw [← Finset.mul_sum]; change avg (fun y => a y ^ 2 + b y ^ 2) = 1; rw [avg_add]; exact hAB)
      have ht_mem : ∀ y ∈ Finset.univ, t y ∈ Set.Icc (0 : ℝ) 1 := fun y _ => by
        dsimp [t]; split_ifs with h0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hp : 0 < a y ^ 2 + b y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
          exact ⟨div_nonneg (sq_nonneg _) hp.le, (div_le_one hp).mpr (by linarith [sq_nonneg (a y)])⟩
      have hj := h2_concaveOn.le_map_sum hw_nn hw_sum ht_mem; simp only [smul_eq_mul] at hj
      have hwt : ∑ y : Fin n → Bool, w y * t y = B := by
        have h1 : ∀ y : Fin n → Bool, w y * t y = (2 : ℝ)⁻¹ ^ n * b y ^ 2 := fun y => by
          dsimp [w, t]; split_ifs with h0
          · have hb0 : b y = 0 := by nlinarith [sq_nonneg (a y), sq_nonneg (b y)]
            simp [hb0]
          · field_simp [h0]
        simp_rw [h1, ← Finset.mul_sum]; rfl
      have hwh : ∑ y : Fin n → Bool, w y * h2 (t y) = avg (fun y => (a y ^ 2 + b y ^ 2) * h2 (b y ^ 2 / (a y ^ 2 + b y ^ 2))) := by
        unfold avg; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [w, t]; split_ifs with h0
        · simp [h0]
        · ring
      rw [hwt, hwh] at hj; exact hj
    have havg_g : avg (fun x => negMulLog (g x ^ 2)) = avg (fun y => (negMulLog (g0 y ^ 2) + negMulLog (g1 y ^ 2)) / 2) := (by rw [avg_cons, ← avg_add]; unfold avg; rw [mul_div_assoc, Finset.sum_div])
    have hcomb := avg_mono hpt_y; rw [avg_sub, avg_sub, avg_const_mul] at hcomb; have hh2B : h2 B = negMulLog A + negMulLog B := by unfold h2; rw [show 1 - B = A by linarith, add_comm]
    rw [hent_split, havg_g]; linarith [ih_unnorm a, ih_unnorm b]
private theorem thm4_block_residual {n : ℕ} (a : (Fin n → Bool) → ℝ) (_ha1 : avg (fun x => a x ^ 2) = 1) (K : Finset (Fin n)) :
    let M (L : Finset (Fin n)) := ∑ T ∈ L.powerset, negMulLog (∑ U ∈ Lᶜ.powerset, fh a (U ∪ T) ^ 2)
    let b (L : Finset (Fin n)) := avg fun z => entF fun x => a fun i => if i ∈ L then z i else x i
    let ρ (L : Finset (Fin n)) := (entF a - M Lᶜ) - (M Lᶜ - b L)
    ρ K = entF a + b K - 2 * M Kᶜ ∧ 0 ≤ ρ K ∧
    ρ K + ρ Kᶜ = b K + b Kᶜ - 2 * (M K + M Kᶜ - entF a) := by
  intro M b ρ
  refine ⟨by dsimp [ρ]; ring, ?_, by dsimp [ρ]; rw [compl_compl]; ring⟩
  let rK : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun z x => a fun i => if i ∈ K then z i else x i
  have hfh_rK : ∀ (z : Fin n → Bool) (U : Finset (Fin n)), fh (rK z) U = if U ⊆ Kᶜ then ∑ S ∈ K.powerset, fh a (S ∪ U) * chi S z else 0 := fun z U => by
    by_cases hU : U ⊆ Kᶜ
    · rw [if_pos hU]
      have hexp : ∀ x : Fin n → Bool, rK z x * chi U x = ∑ W : Finset (Fin n), fh a W * chi (W ∩ K) z * (chi (W \ K) x * chi U x) := fun x => by
        dsimp [rK]; conv_lhs => rw [fourier_inversion a]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun W _ => ?_
        have hchi_sp : chi W (fun i => if i ∈ K then z i else x i) = chi (W ∩ K) z * chi (W \ K) x := by
          unfold chi; rw [← Finset.prod_filter_mul_prod_filter_not W (fun i => i ∈ K)]; congr 1
          · refine Finset.prod_congr (by ext i; simp) fun i hi => by dsimp only; rw [if_pos (Finset.mem_inter.mp hi).2]
          · refine Finset.prod_congr (by ext i; simp [Finset.mem_sdiff]) fun i hi => by dsimp only; rw [if_neg (Finset.mem_sdiff.mp hi).2]
        rw [hchi_sp]; ring
      unfold fh; simp_rw [hexp]; rw [avg_sum]; have hW : ∀ W : Finset (Fin n), avg (fun x => fh a W * chi (W ∩ K) z * (chi (W \ K) x * chi U x)) = if W \ K = U then fh a W * chi (W ∩ K) z else 0 := fun W => by rw [avg_const_mul, avg_chi_mul_chi]; split_ifs <;> ring
      simp_rw [hW, ← Finset.sum_filter]
      symm; refine Finset.sum_bij (fun S _ => S ∪ U) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        ext i; simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
        · rintro ⟨h1 | h2, hiK⟩; exact (hiK (Finset.mem_powerset.mp hS h1)).elim; exact h2
        · intro hiU; exact ⟨Or.inr hiU, Finset.mem_compl.mp (hU hiU)⟩
      · intro S1 h1 S2 h2 heq; ext i; constructor
        · intro hi1; have hiK := Finset.mem_powerset.mp h1 hi1
          have hmem : i ∈ S2 ∪ U := heq ▸ Finset.mem_union_left U hi1
          rcases Finset.mem_union.mp hmem with h2' | hU'; exact h2'; exact (Finset.mem_compl.mp (hU hU') hiK).elim
        · intro hi2; have hiK := Finset.mem_powerset.mp h2 hi2
          have hmem : i ∈ S1 ∪ U := heq.symm ▸ Finset.mem_union_left U hi2
          rcases Finset.mem_union.mp hmem with h1' | hU'; exact h1'; exact (Finset.mem_compl.mp (hU hU') hiK).elim
      · intro W hW; have hsd := (Finset.mem_filter.mp hW).2
        refine ⟨W ∩ K, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
        rw [← hsd]; ext i; by_cases hiK : i ∈ K <;> simp [hiK]
      · intro S hS; congr 2; ext i; simp only [Finset.mem_inter, Finset.mem_union]; constructor
        · intro hiS; exact ⟨Or.inl hiS, Finset.mem_powerset.mp hS hiS⟩
        · rintro ⟨h1 | h2, hiK⟩; exact h1; exact (Finset.mem_compl.mp (hU h2) hiK).elim
    · rw [if_neg hU]
      have hex : ∃ i ∈ U, i ∈ K := (by by_contra hall; push Not at hall; exact hU fun i hi => Finset.mem_compl.mpr (hall i hi)); obtain ⟨i, hiU, hiK⟩ := hex
      have hfl_rK : ∀ x : Fin n → Bool, rK z (fl x i) = rK z x := fun x => by
        dsimp [rK]; congr 1; ext j; by_cases hjK : j ∈ K
        · simp [hjK]
        · have hji : j ≠ i := fun h => hjK (h ▸ hiK)
          simp [hjK, fl, hji]
      have h1 : fh (rK z) U = -fh (rK z) U := by
        unfold fh; conv_lhs => rw [← avg_flip i]
        simp_rw [hfl_rK, chi_flip U _ i, if_pos hiU]; rw [show (fun x => rK z x * -chi U x) = fun x => -(rK z x * chi U x) from funext fun _ => by ring, avg_neg_fn]
      linarith
  let FT (T : Finset (Fin n)) (z : Fin n → Bool) : ℝ := ∑ S ∈ K.powerset, fh a (S ∪ T) * chi S z
  have hFT_fh : ∀ T ∈ Kᶜ.powerset, ∀ S : Finset (Fin n), fh (FT T) S = if S ∈ K.powerset then fh a (S ∪ T) else 0 := fun T _ S => by
    change avg (fun z => FT T z * chi S z) = _; dsimp [FT]; simp_rw [Finset.sum_mul]; rw [avg_sum]
    have hterm : ∀ R : Finset (Fin n), avg (fun z => fh a (R ∪ T) * chi R z * chi S z) = if R = S then fh a (S ∪ T) else 0 := fun R => by
      have h1 : (fun z => fh a (R ∪ T) * chi R z * chi S z) = fun z => fh a (R ∪ T) * (chi R z * chi S z) := funext fun _ => by ring
      rw [h1, avg_const_mul, avg_chi_mul_chi]; split_ifs with h <;> simp [h]
    simp_rw [hterm, Finset.sum_ite_eq']
  have hFT_parseval : ∀ T ∈ Kᶜ.powerset, avg (fun z => FT T z ^ 2) = ∑ S ∈ K.powerset, fh a (S ∪ T) ^ 2 := fun T hT => by
    rw [← parseval (FT T)]; simp_rw [hFT_fh T hT]; have hsq : ∀ S : Finset (Fin n), (if S ∈ K.powerset then fh a (S ∪ T) else 0) ^ 2 = if S ∈ K.powerset then fh a (S ∪ T) ^ 2 else 0 := fun S => by split_ifs <;> ring
    simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hFT_ent : ∀ T ∈ Kᶜ.powerset, entF (FT T) = ∑ S ∈ K.powerset, negMulLog (fh a (S ∪ T) ^ 2) := fun T hT => by
    unfold entF; simp_rw [hFT_fh T hT]; have hsq : ∀ S : Finset (Fin n), negMulLog ((if S ∈ K.powerset then fh a (S ∪ T) else 0) ^ 2) = if S ∈ K.powerset then negMulLog (fh a (S ∪ T) ^ 2) else 0 := fun S => by split_ifs <;> simp
    simp_rw [hsq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hent_part : entF a = ∑ T ∈ Kᶜ.powerset, ∑ S ∈ K.powerset, negMulLog (fh a (S ∪ T) ^ 2) := (by unfold entF; rw [part_bij_U K (fun W => negMulLog (fh a W ^ 2))]; exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by rw [Finset.union_comm])
  have hb_part : b K = ∑ T ∈ Kᶜ.powerset, avg (fun z => negMulLog (FT T z ^ 2)) := by
    dsimp [b]; rw [← avg_sum]; refine congrArg avg (funext fun z => ?_); change ∑ U : Finset (Fin n), negMulLog (fh (rK z) U ^ 2) = _; simp_rw [hfh_rK z]
    have hpt : ∀ U : Finset (Fin n), negMulLog ((if U ⊆ Kᶜ then ∑ S ∈ K.powerset, fh a (S ∪ U) * chi S z else 0) ^ 2) = if U ∈ Kᶜ.powerset then negMulLog (FT U z ^ 2) else 0 := fun U => by
      by_cases hU : U ⊆ Kᶜ <;> simp [hU, Finset.mem_powerset, FT]
    rw [Finset.sum_congr rfl fun U _ => hpt U, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hM_part : M Kᶜ = ∑ T ∈ Kᶜ.powerset, negMulLog (∑ S ∈ K.powerset, fh a (S ∪ T) ^ 2) := (by dsimp [M]; rw [compl_compl])
  have hρ_sum : ρ K = ∑ T ∈ Kᶜ.powerset, (entF (FT T) + avg (fun z => negMulLog (FT T z ^ 2)) - 2 * negMulLog (avg fun z => FT T z ^ 2)) := by
    have h1 : ρ K = entF a + b K - 2 * M Kᶜ := (by dsimp [ρ]; ring); rw [h1, hent_part, hb_part, hM_part, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T hT => by rw [hFT_ent T hT, hFT_parseval T hT]
  rw [hρ_sum]; refine Finset.sum_nonneg fun T hT => ?_
  set q := avg fun z => FT T z ^ 2; have hq_nn : 0 ≤ q := avg_nonneg fun _ => sq_nonneg _
  rcases hq_nn.eq_or_lt with hq0 | hq_pos
  · have hFT0 : ∀ z, FT T z = 0 := fun z => by
      have h1 : ∑ w : Fin n → Bool, FT T w ^ 2 = 0 := by
        have := hq0.symm; rcases mul_eq_zero.mp this with h2 | h2
        · exfalso; exact absurd h2 (by positivity)
        · exact h2
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 z (Finset.mem_univ z))
    have hfh0 : ∀ S, fh (FT T) S = 0 := fun S => by unfold fh avg; simp [hFT0]
    simp [← hq0, entF, hfh0, hFT0, avg]
  · let g : (Fin n → Bool) → ℝ := fun z => FT T z / √q
    have hg1 : avg (fun z => g z ^ 2) = 1 := (by dsimp [g]; simp_rw [div_pow, sq_sqrt hq_pos.le, div_eq_inv_mul]; rw [avg_const_mul]; exact inv_mul_cancel₀ hq_pos.ne')
    have hfh_sc : ∀ S, fh (FT T) S ^ 2 = q * fh g S ^ 2 := fun S => by
      have h1 : fh (FT T) S = √q * fh g S := (by unfold fh; rw [← avg_const_mul]; refine congrArg avg (funext fun z => ?_); dsimp [g]; field_simp [(sqrt_pos.mpr hq_pos).ne']); rw [h1, mul_pow, sq_sqrt hq_pos.le]
    have hent_sc : entF (FT T) = q * entF g + negMulLog q := (by unfold entF; simp_rw [hfh_sc, negMulLog_mul_pos hq_pos (sq_nonneg _)]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, parseval, hg1, mul_one]; unfold negMulLog; ring)
    have havg_sc : avg (fun z => negMulLog (FT T z ^ 2)) = q * avg (fun z => negMulLog (g z ^ 2)) + negMulLog q := by
      have hpt : ∀ z, negMulLog (FT T z ^ 2) = q * negMulLog (g z ^ 2) - (q * log q) * g z ^ 2 := fun z => by have h1 : FT T z ^ 2 = q * g z ^ 2 := (by dsimp [g]; rw [div_pow, sq_sqrt hq_pos.le]; field_simp [hq_pos.ne']); rw [h1, negMulLog_mul_pos hq_pos (sq_nonneg _)]; ring
      simp_rw [hpt]; rw [avg_sub, avg_const_mul, avg_const_mul, hg1, mul_one]; unfold negMulLog; ring
    rw [hent_sc, havg_sc]; have hmu := maassen_uffink_cube n g hg1; nlinarith
/-! ### Final Assembly: Unconditional Proof of `R39.H1` -/
private theorem main_proof : OMA.R_wpc_entropy_influence_conjecture_R39.H1 := by
  dsimp only [OMA.R_wpc_entropy_influence_conjecture_R39.H1]
  refine ⟨fun n => ⟨fun a ha1 => ?_, fun f => ?_, fun a i j hij => ?_⟩, fun G _ _ _ => ?_, fun φ hφ => ?_⟩
  · have ha1' : avg (fun x => a x ^ 2) = 1 := ha1
    have h2b := op1_2b_real a ha1'; have h3a := op1_3a_decomp_and_bound a ha1'; have hbr := thm4_block_residual a ha1'; have hsum_sq : ∑ U : Finset (Fin n), fh a U ^ 2 = 1 := (by rw [parseval, ha1'])
    have hV_le : (1 - ∑ U : Finset (Fin n), fh a U ^ 4) * log 2 ≤ 2 * log 2 * (1 - fh a ∅ ^ 2) * (1 - (1 - fh a ∅ ^ 2) / 2) := by
      have h4_ge : fh a ∅ ^ 4 ≤ ∑ U : Finset (Fin n), fh a U ^ 4 := Finset.single_le_sum (f := fun U : Finset (Fin n) => fh a U ^ 4) (fun _ _ => by positivity) (Finset.mem_univ ∅)
      have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; have halg : 1 - fh a ∅ ^ 4 = 2 * (1 - fh a ∅ ^ 2) * (1 - (1 - fh a ∅ ^ 2) / 2) := (by ring)
      have hmul := mul_le_mul_of_nonneg_right (show 1 - ∑ U : Finset (Fin n), fh a U ^ 4 ≤ 1 - fh a ∅ ^ 4 by linarith only [h4_ge]) hlog2
      rw [halg] at hmul; linarith only [hmul]
    have hEz_le : (∑ U : Finset (Fin n), negMulLog (avg fun x => fh (fun y => a y * a (y ∆ x)) U ^ 2)) - avg (fun z => ∑ U : Finset (Fin n), negMulLog (fh (fun y => a y * a (y ∆ z)) U ^ 2)) ≤ (∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (fh (fun y => a y * a (y ∆ z)) U ^ 2) (fh (fun y => a y * a (y ∆ fl z j)) U ^ 2)) -
        ((∑ U, ∑ Z, negMulLog ((2 : ℝ)⁻¹ ^ n * fh (fun y => a y * a (y ∆ fsetToBool Z)) U ^ 2)) - ∑ U, ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, (2 : ℝ)⁻¹ ^ n * fh (fun y => a y * a (y ∆ fsetToBool (W ∪ T))) U ^ 2)) := by
      linarith only [h2b.2]
    have hBZU_le_S1 : (∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (fh (fun y => a y * a (y ∆ z)) U ^ 2) (fh (fun y => a y * a (y ∆ fl z j)) U ^ 2)) - ((∑ U, ∑ Z, negMulLog ((2 : ℝ)⁻¹ ^ n * fh (fun y => a y * a (y ∆ fsetToBool Z)) U ^ 2)) -
          ∑ U, ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, (2 : ℝ)⁻¹ ^ n * fh (fun y => a y * a (y ∆ fsetToBool (W ∪ T))) U ^ 2)) ≤
        ∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (fh (fun y => a y * a (y ∆ z)) U ^ 2) (fh (fun y => a y * a (y ∆ fl z j)) U ^ 2) := by
      linarith only [h2b.1]
    have hBZU_var : (1 - ∑ U : Finset (Fin n), fh a U ^ 4) * log 2 + 2 * (1 - fh a ∅ ^ 2) * ∑ j : Fin n, infC a j ≤ 2 * log 2 * (1 - fh a ∅ ^ 2) * (1 - (1 - fh a ∅ ^ 2) / 2) + 2 * (1 - fh a ∅ ^ 2) * ∑ j : Fin n, infC a j := (by linarith only [hV_le])
    refine ⟨hEz_le, hBZU_le_S1, h3a.1, hBZU_var, fun hmon => ?_, hbr⟩
    have hmon' : ∀ j : Fin n, infC a j = |fh a {j}| := hmon; have hsq_eq : ∑ j : Fin n, infC a j ^ 2 = ∑ j : Fin n, fh a {j} ^ 2 := Finset.sum_congr rfl fun j _ => by rw [hmon' j, sq_abs]
    have hW1_le : ∑ j : Fin n, fh a {j} ^ 2 ≤ 1 := by
      rw [← hsum_sq]; have hinj : Set.InjOn (fun j : Fin n => ({j} : Finset (Fin n))) (↑(Finset.univ : Finset (Fin n))) := fun j1 _ j2 _ h => Finset.singleton_injective h; rw [← Finset.sum_image (f := fun U : Finset (Fin n) => fh a U ^ 2) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h2m : 0 ≤ 2 - 2 * log 2 := (by linarith only [log_two_lt_d9])
    have hS1_w1 : (∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (fh (fun x => a x * a (x ∆ z)) U ^ 2) (fh (fun x => a x * a (x ∆ fl z j)) U ^ 2)) ≤ 2 * log 2 * (∑ j : Fin n, infC a j) + (2 - 2 * log 2) * ∑ j : Fin n, fh a {j} ^ 2 := (by rw [← hsq_eq]; exact h3a.2)
    have hS1_const : (∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (fh (fun x => a x * a (x ∆ z)) U ^ 2) (fh (fun x => a x * a (x ∆ fl z j)) U ^ 2)) ≤ 2 * log 2 * (∑ j : Fin n, infC a j) + 2 - 2 * log 2 := (by have hmul := mul_le_mul_of_nonneg_left hW1_le h2m; linarith only [hS1_w1, hmul])
    exact ⟨hS1_w1, hS1_const⟩
  · have hs1 : avg (fun x => (sgn ∘ f) x ^ 2) = 1 := by simp [sgn_sq, avg_const]
    have h3a := op1_3a_decomp_and_bound (sgn ∘ f) hs1; have hsp := thm4_var_entropy_sparsity f
    refine ⟨fun hp => ?_, hsp.1, hsp.2⟩
    have h4_ge : fh (sgn ∘ f) ∅ ^ 4 ≤ ∑ U : Finset (Fin n), fh (sgn ∘ f) U ^ 4 := Finset.single_le_sum (f := fun U : Finset (Fin n) => fh (sgn ∘ f) U ^ 4) (fun _ _ => by positivity) (Finset.mem_univ ∅)
    have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; have halg : 1 - fh (sgn ∘ f) ∅ ^ 4 = 2 * (1 - fh (sgn ∘ f) ∅ ^ 2) * (1 - (1 - fh (sgn ∘ f) ∅ ^ 2) / 2) := (by ring); have hsb := op1_3b_small_bias f hp
    have hmul := mul_le_mul_of_nonneg_right (show 1 - ∑ U : Finset (Fin n), fh (sgn ∘ f) U ^ 4 ≤ 1 - fh (sgn ∘ f) ∅ ^ 4 by linarith only [h4_ge]) hlog2
    rw [halg] at hmul
    have hres : (∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z => dPair (fh (fun x => (sgn ∘ f) x * (sgn ∘ f) (x ∆ z)) U ^ 2) (fh (fun x => (sgn ∘ f) x * (sgn ∘ f) (x ∆ fl z j)) U ^ 2)) - ((∑ U, ∑ Z, negMulLog ((2 : ℝ)⁻¹ ^ n * fh (fun x => (sgn ∘ f) x * (sgn ∘ f) (x ∆ fsetToBool Z)) U ^ 2)) -
          ∑ U, ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, (2 : ℝ)⁻¹ ^ n * fh (fun x => (sgn ∘ f) x * (sgn ∘ f) (x ∆ fsetToBool (W ∪ T))) U ^ 2)) ≤
        2 * log 2 * ∑ j : Fin n, infC (sgn ∘ f) j := by
      linarith only [h3a.1, hmul, hsb]
    exact hres
  · exact thm4_two_par_inf a i j hij
  · have ht2 := thm2_tsallis_abelian G
    refine ⟨ht2.1, fun φ hφ => ⟨ht2.2 φ hφ, thm3_p0_flow G φ hφ⟩⟩
  · exact thm3_omega2_flow φ hφ
end OMA.FEIR39H1
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R39.H1 := OMA.FEIR39H1.main_proof
