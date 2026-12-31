-- Credit: @asystemoffields
import OMAReductions.R_wpc_entropy_influence_conjecture_R38

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R38.H1`
We prove all four unified Phase-67 breakthroughs bundled in
`OMA.R_wpc_entropy_influence_conjecture_R38.H1` using a single 1-bit concavity engine
(`u(q) = h_2(q) - 2q(1-q)`, `g(q) = ψ(2√(q(1-q)))`, `v(q) = h_2(q) + ψ(2√(q(1-q)))`),
purely with finite sums and elementary calculus (zero `MeasureTheory`, zero integrals):
1. **Part 1 (`1-Bit Concavity Engine`)**: exact strict concavity on `[0, 1]` of `u`, `g`, `v`,
   exact second-derivative cancellation `v''(q) = -artanh(s(q))/(2(q-q^2)^(3/2))`, analytic
   inequalities `u(m) ≤ L(m)`, `v(m) ≤ 4 L(m)` on `[0, 1/2]`, `g(q) ≤ 2 q`, `v(q) ≤ L(q) + 3 q`,
   and `Φ_exact(q)` upper bounds on `[1/2, 1]` and `[0, 1]`.
2. **Part 2 (`RF-1` & `RF-2`)**: Harper's edge-isoperimetric inequality, exact Theorem A
   decomposition, pointwise `ρ_i ≤ u(I_i) ≤ (2 log 2) I(1_{E_i})` and
   `H_{cond,i} + E_i ≤ v(I_i) ≤ (8 log 2) I(1_{E_i})`, Han's inequality, random-restriction
   polynomial bound `restrHp f p ≤ (4 log 2) p^2 E_piv(f)`, global zero-constant bound
   `H_full(f) ≤ (4 log 2) E_piv(f)`, and logarithmic `R31 Thm 2` sharpening.
3. **Part 3 (`RF-3` & `RF-4`)**: inductive deterministic decision tree `DTree n`, joint
   perspective concavity of `(D, I) ↦ D · v(I/D)`, exact adaptive peeling identities,
   deterministic average-query FEI, and randomized zero-error decision-tree FEI.
4. **Part 4 (`OP1-2A`)**: entropy tensorization, real perspective concavity of `g`, universal
   real bound `E_z(a) ≤ S_1(a) ≤ ∑_j Φ_exact(I_j(a))`, exact `[1/2, 1]` closure, quadratic
   excess `< 1/2` bound, and `I_max` bound.
5. **Part 5 (`OP1-2B`)**: hyperplane support `h_U(z) = χ_U(z) h_U(z)`, exact Han-deficit
   identity `S_1 - E_z = H(Z | U) - ∑_j H(Z_j | U, Z_{-j})`, and exact hyperplane lower bound
   `0 ≤ H(Z_U | U, Z_{U^c}) ≤ S_1 - E_z`.
-/

namespace OMA.FEIR38H1

open OMA.S_wpc_entropy_influence_conjecture Finset Real Function
open scoped symmDiff

/-! ### Part 0: Core Discrete Fourier & Real-Hypercube Toolkit -/
private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ := ∏ i ∈ S, sgn (x i)
private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ := avg fun x => g x * chi S x
private noncomputable def entF {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ S : Finset (Fin n), negMulLog (fh g S ^ 2)
private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := update x i !(x i)
private noncomputable def di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ := (g (update x i false) - g (update x i true)) / 2
private noncomputable def dirE {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ i, avg fun x => di g i x ^ 2
private noncomputable def infC {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ := ∑ S with i ∈ S, fh g S ^ 2
private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by cases a <;> cases b <;> norm_num [sgn]
private lemma fl_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : Fin n → Bool => fl x i) := fun x => by
  ext j; by_cases hj : j = i <;> simp [fl, hj]
private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x := fl_invol i x
private lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) : avg (fun x => g x + h x) = avg g + avg h := by simp only [avg, Finset.sum_add_distrib, mul_add]
private lemma avg_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) : avg (fun x => g x - h x) = avg g - avg h := by simp only [avg, Finset.sum_sub_distrib, mul_sub]
private lemma avg_neg_fn {n : ℕ} (g : (Fin n → Bool) → ℝ) : avg (fun x => -g x) = -avg g := by unfold avg; rw [Finset.sum_neg_distrib]; ring
private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) : avg (fun x => c * g x) = c * avg g := by simp only [avg, ← Finset.mul_sum]; ring
private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp
private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)
private lemma avg_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) : avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)
private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) : avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  simp only [avg, Finset.mul_sum]; exact Finset.sum_comm
private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (fl x i)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (fl_invol i).toPerm g
private lemma avg_symmDiff {n : ℕ} (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (x ∆ z)) = avg g := by
  have hinv : Function.Involutive (fun x : Fin n → Bool => x ∆ z) := fun x => by
    ext i; simp [Pi.symmDiff_apply]
  unfold avg; congr 1; exact Equiv.sum_comp hinv.toPerm g
private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg; rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g, Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring
private lemma sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (A : Finset ι) (a b : ι → ℝ) :
    ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) =
          b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
      have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) = a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]; congr 1; exact Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq; have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun T => T.erase j) heq
    · rw [Finset.disjoint_left]; intro S hS him; rcases Finset.mem_image.mp him with ⟨T, _, rfl⟩; exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))
private lemma chi_flip {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) : chi S (fl x i) = if i ∈ S then -chi S x else chi S x := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]; unfold chi fl; rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
    have hrest : ∏ j ∈ S.erase i, sgn (update x i (!(x i)) j) = ∏ j ∈ S.erase i, sgn (x j) := Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; cases x i <;> simp [sgn]
  · rw [if_neg hi]; unfold chi fl; exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
private lemma chi_symmDiff {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) : chi S (x ∆ y) = chi S x * chi S y := by
  unfold chi; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by simp [sgn_xor]
private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) : chi S x * chi T x = chi (S ∆ T) x := by
  have h : ∀ A : Finset (Fin n), chi A x = ∏ i : Fin n, if i ∈ A then sgn (x i) else 1 := fun A => by
    unfold chi; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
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
    have h2 : avg (fun x => chi S (fl x i)) = -avg (fun x => chi S x) := by
      rw [show (fun x => chi S (fl x i)) = fun x => -chi S x from funext fun x => by rw [chi_flip, if_pos hi], avg_neg_fn]
    linarith
private lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) : avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi, avg_chi]; by_cases h : S = T <;> simp [h]
private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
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
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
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
        unfold avg
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h, inv_pow]; field_simp
private lemma di_update_self {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) (b : Bool) : di g i (update x i b) = di g i x := by simp [di]
private lemma di_sq_eq_fl {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : di g i x ^ 2 = ((g x - g (fl x i)) / 2) ^ 2 := by
  unfold di fl; cases hxi : x i
  · have hf : update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [hf]
  · have ht : update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [ht]; ring
private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool, h x * (sgn (x i) * v x) + h (fl x i) * (sgn (fl x i i) * v (fl x i)) = 2 * (di h i x * v x) := fun x => by
    unfold fl di; rw [Function.update_self, hv x !(x i)]; cases hxi : x i
    · have hf : update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hf]; ring
    · have ht : update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, ht]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x))
  have h2 : avg (fun x => h x * (sgn (x i) * v x)) + avg (fun x => h (fl x i) * (sgn (fl x i i) * v (fl x i))) =
      avg (fun x => 2 * (di h i x * v x)) := by rw [← avg_add]; exact congrArg avg (funext hpair)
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
private lemma sum_filter_insert {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n) with i ∈ S, F S = ∑ T : Finset (Fin n) with i ∉ T, F (insert i T) := by
  refine Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by simp) ?_ ?_ ?_
  · intro S₁ h1 S₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simpa [Finset.insert_erase h1, Finset.insert_erase h2] using congrArg (insert i) heq
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT; exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; rw [Finset.insert_erase hS]
private lemma avg_di_sq_eq_infC {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) : avg (fun x => di g i x ^ 2) = infC g i := by
  rw [← parseval]; simp_rw [fh_di]
  have hsq : ∀ T : Finset (Fin n), (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 =
      if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hsq, ← Finset.sum_filter]; exact (sum_filter_insert i (fun S => fh g S ^ 2)).symm
private lemma dirE_eq_sum_infC {n : ℕ} (g : (Fin n → Bool) → ℝ) : dirE g = ∑ i : Fin n, infC g i := by
  unfold dirE; exact Finset.sum_congr rfl fun i _ => avg_di_sq_eq_infC g i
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
  unfold fh; rw [← avg_flip i]
  have hpt : ∀ x, g (fl (fl x i) i) * chi S (fl x i) = if i ∈ S then -(g x * chi S x) else g x * chi S x := fun x => by
    rw [fl_fl, chi_flip]; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hpt]; by_cases hi : i ∈ S
  · simp only [hi, ite_true]; exact avg_neg_fn _
  · simp [hi]
private lemma negMulLog_mul_pos {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) : negMulLog (c * q) = c * negMulLog q - c * q * log c := by
  rcases hq.eq_or_lt with rfl | hqpos
  · simp [negMulLog]
  · unfold negMulLog; rw [log_mul hc.ne' hqpos.ne']; ring
private lemma negMulLog_le_one_sub {p : ℝ} (hp : 0 ≤ p) : negMulLog p ≤ 1 - p := by
  rcases hp.eq_or_lt with rfl | hppos
  · simp [negMulLog]
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hppos); rw [log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hppos.le; have hsimp : p * (p⁻¹ - 1) = 1 - p := by field_simp [hppos.ne']
    unfold negMulLog; linarith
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
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have h1 := negMulLog_add_le (ha j (Finset.mem_insert_self j s))
      (Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have h2 := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    linarith

/-! ### Part 1: Exact 1-Bit Concavity Engine (`u`, `g`, `v`, `Φ`) -/
private noncomputable def h2 (q : ℝ) : ℝ := negMulLog q + negMulLog (1 - q)
private noncomputable def psi (s : ℝ) : ℝ := -(negMulLog (1 + s) + negMulLog (1 - s)) / 2
private noncomputable def gphi (q : ℝ) : ℝ := psi (2 * √(q - q ^ 2))
private noncomputable def ufn (q : ℝ) : ℝ := h2 q - 2 * (q - q ^ 2)
private noncomputable def vfn (q : ℝ) : ℝ := h2 q + gphi q
private noncomputable def Phifn (q : ℝ) : ℝ :=
  let p := 2 * (q - q ^ 2); (2 * log 2) / 2 * p + (1 - p) * psi (p / (1 - p))
private noncomputable def artanh (s : ℝ) : ℝ := (log (1 + s) - log (1 - s)) / 2
private noncomputable def dgphi (q : ℝ) : ℝ := ((1 - 2 * q) / √(q - q ^ 2)) * artanh (2 * √(q - q ^ 2))
private lemma hasDerivAt_artanh {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) : HasDerivAt artanh (1 / (1 - s ^ 2)) s := by
  have h1 : HasDerivAt (fun u => log (1 + u)) (1 / (1 + s)) s := by simpa [one_div] using ((hasDerivAt_id' s).const_add 1).log h1p.ne'
  have h2 : HasDerivAt (fun u => log (1 - u)) (-1 / (1 - s)) s := ((hasDerivAt_id' s).const_sub 1).log h1m.ne'
  have hd := (h1.sub h2).div_const 2; have hfac : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
  exact hd.congr_deriv (by rw [hfac]; field_simp [h1p.ne', h1m.ne']; ring)
private lemma hasDerivAt_psi {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) : HasDerivAt psi (artanh s) s := by
  have h1 : HasDerivAt (fun u => (1 + u) * log (1 + u)) (log (1 + s) + 1) s := by
    have ha : HasDerivAt (fun u => 1 + u) 1 s := (hasDerivAt_id' s).const_add 1
    have hb : HasDerivAt (fun u => log (1 + u)) (1 / (1 + s)) s := by simpa [one_div] using ha.log h1p.ne'
    exact (ha.mul hb).congr_deriv (by field_simp [h1p.ne'])
  have h2 : HasDerivAt (fun u => (1 - u) * log (1 - u)) (-(log (1 - s) + 1)) s := by
    have ha : HasDerivAt (fun u => 1 - u) (-1) s := (hasDerivAt_id' s).const_sub 1
    have hb : HasDerivAt (fun u => log (1 - u)) (-1 / (1 - s)) s := ha.log h1m.ne'
    exact (ha.mul hb).congr_deriv (by field_simp [h1m.ne']; ring)
  have heq : psi = fun u => ((1 + u) * log (1 + u) + (1 - u) * log (1 - u)) / 2 := by
    ext u; simp [psi, negMulLog]; ring
  rw [heq]; exact ((h1.add h2).div_const 2).congr_deriv (by unfold artanh; ring)
private lemma hasDerivAt_h2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : HasDerivAt h2 (log (1 - q) - log q) q := by
  have h1q : 0 < 1 - q := by linarith
  have h1 : HasDerivAt (fun t => -(t * log t)) (-(log q + 1)) q := ((hasDerivAt_id' q).mul (hasDerivAt_log hq0.ne')).neg.congr_deriv (by field_simp [hq0.ne'])
  have h2' : HasDerivAt (fun t => -((1 - t) * log (1 - t))) (log (1 - q) + 1) q := by
    have ha : HasDerivAt (fun t => 1 - t) (-1) q := (hasDerivAt_id' q).const_sub 1
    have hb : HasDerivAt (fun t => log (1 - t)) (-1 / (1 - q)) q := ha.log h1q.ne'
    exact (ha.mul hb).neg.congr_deriv (by field_simp [h1q.ne']; ring)
  have heq : h2 = fun t => -(t * log t) + -((1 - t) * log (1 - t)) := by ext t; simp [h2, negMulLog]; ring
  rw [heq]; exact (h1.add h2').congr_deriv (by ring)
private lemma hasDerivAt_dh2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : HasDerivAt (fun t => log (1 - t) - log t) (-(1 / (q - q ^ 2))) q := by
  have h1q : 0 < 1 - q := by linarith
  have h1 : HasDerivAt (fun t => log (1 - t)) (-1 / (1 - q)) q := ((hasDerivAt_id' q).const_sub 1).log h1q.ne'
  have h2' : HasDerivAt log (q⁻¹) q := hasDerivAt_log hq0.ne'
  exact (h1.sub h2').congr_deriv (by
    have hqq : q - q ^ 2 = q * (1 - q) := by ring
    rw [hqq]; field_simp [hq0.ne', h1q.ne']; ring)
private lemma artanh_gt_self {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : s < artanh s := by
  let f : ℝ → ℝ := fun u => artanh u - u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) s, HasDerivAt f (u ^ 2 / (1 - u ^ 2)) u := fun u hu => by
    have hu1 : u < 1 := lt_trans hu.2 hs1; have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
    exact ((hasDerivAt_artanh (by linarith [hu.1]) (by linarith)).sub (hasDerivAt_id' u)).congr_deriv (by field_simp [hden]; ring)
  have hcont : ContinuousOn f (Set.Icc 0 s) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
    · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2, hs1]
  have hmono : StrictMonoOn f (Set.Icc 0 s) := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont fun u hu => by
    rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]; exact div_pos (sq_pos_of_pos hu.1) (by nlinarith [hu.1, hu.2, hs1])
  have hlt := hmono ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0; have hf0 : f 0 = 0 := by simp [f, artanh]
  dsimp [f] at hlt; rw [show artanh 0 - 0 = 0 from hf0] at hlt; linarith
private lemma psi_ge_half_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s ^ 2 / 2 ≤ psi s := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp [psi, negMulLog]
  let f : ℝ → ℝ := fun u => psi u - u ^ 2 / 2
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.add ?_ ?_)) 2
    · exact continuous_negMulLog.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _)
    · exact continuous_negMulLog.continuousOn.comp (continuousOn_const.sub continuousOn_id) (fun _ _ => Set.mem_univ _)
  have hdf : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (artanh u - u) u := fun u hu =>
    ((hasDerivAt_psi (by linarith [hu.1]) (by linarith [hu.2])).sub
      ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by push_cast; ring)
  have hmono : MonotoneOn f (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (fun u hu => by rw [interior_Icc] at hu; exact (hdf u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [interior_Icc] at hu; rw [(hdf u hu).deriv]; linarith [artanh_gt_self hu.1 hu.2])
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0; have hf0 : f 0 = 0 := by simp [f, psi, negMulLog]
  dsimp [f] at hle; rw [show psi 0 - 0 ^ 2 / 2 = 0 from hf0] at hle; linarith
private lemma psi_monoOn : MonotoneOn psi (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
  · refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.add ?_ ?_)) 2
    · exact continuous_negMulLog.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _)
    · exact continuous_negMulLog.continuousOn.comp (continuousOn_const.sub continuousOn_id) (fun _ _ => Set.mem_univ _)
  · intro u hu; rw [interior_Icc] at hu; exact (hasDerivAt_psi (by linarith [hu.1]) (by linarith [hu.2])).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Icc] at hu; rw [(hasDerivAt_psi (by linarith [hu.1]) (by linarith [hu.2])).deriv]; linarith [hu.1, artanh_gt_self hu.1 hu.2]
private lemma artanh_div_strictMono : StrictMonoOn (fun s => artanh s / s) (Set.Ioo 0 1) := by
  have hlt : ∀ s ∈ Set.Ioo (0 : ℝ) 1, artanh s < s / (1 - s ^ 2) := fun s hs => by
    let f : ℝ → ℝ := fun u => u / (1 - u ^ 2) - artanh u
    have hd : ∀ u ∈ Set.Ioo (0 : ℝ) s, HasDerivAt f (2 * u ^ 2 / (1 - u ^ 2) ^ 2) u := fun u hu => by
      have hu1 : u < 1 := lt_trans hu.2 hs.2; have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
      have h1 : HasDerivAt (fun t => t / (1 - t ^ 2)) ((1 + u ^ 2) / (1 - u ^ 2) ^ 2) u := by
        have h2 : HasDerivAt (fun t => 1 - t ^ 2) (-2 * u) u := ((hasDerivAt_pow 2 u).const_sub 1).congr_deriv (by push_cast; ring)
        exact ((hasDerivAt_id' u).div h2 hden).congr_deriv (by field_simp [hden]; ring)
      exact (h1.sub (hasDerivAt_artanh (by linarith [hu.1]) (by linarith))).congr_deriv (by field_simp [hden]; ring)
    have hcont : ContinuousOn f (Set.Icc 0 s) := by
      refine ContinuousOn.sub (continuousOn_id.div (by fun_prop) fun u hu => by nlinarith [hu.1, hu.2, hs.2]) ?_
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
      · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
      · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2, hs.2]
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont fun u hu => by
      rw [interior_Icc] at hu; rw [(hd u hu).deriv]; exact div_pos (mul_pos two_pos (sq_pos_of_pos hu.1)) (sq_pos_of_pos (by nlinarith [hu.1, hu.2, hs.2]))
    have h0 := hsm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1; have hf0 : f 0 = 0 := by simp [f, artanh]
    dsimp [f] at h0; rw [show 0 / (1 - 0 ^ 2) - artanh 0 = 0 from hf0] at h0; linarith
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id fun u hu => hu.1.ne'
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
    · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2]
  · intro s hs; rw [interior_Ioo] at hs
    have hd : HasDerivAt (fun t => artanh t / t) ((1 / (1 - s ^ 2) * s - artanh s * 1) / s ^ 2) s :=
      (hasDerivAt_artanh (by linarith [hs.1]) (by linarith [hs.2])).div (hasDerivAt_id' s) hs.1.ne'
    rw [hd.deriv]; refine div_pos ?_ (sq_pos_of_pos hs.1)
    have h1 := hlt s hs; have : 1 / (1 - s ^ 2) * s = s / (1 - s ^ 2) := by ring
    linarith
private lemma hasDerivAt_gphi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : HasDerivAt gphi (dgphi q) q := by
  set r : ℝ := √(q - q ^ 2); have hqq : 0 < q - q ^ 2 := by nlinarith
  have hr : 0 < r := sqrt_pos.mpr hqq; have hr2 : r ^ 2 = q - q ^ 2 := sq_sqrt hqq.le
  have h2r_lt : 2 * r < 1 := by
    have : (2 * r) ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith
  have hq_d : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * q) q := (hasDerivAt_id' q).sub (by simpa using hasDerivAt_pow 2 q)
  have hs_d : HasDerivAt (fun t => 2 * √(t - t ^ 2)) ((1 - 2 * q) / r) q := ((hq_d.sqrt hqq.ne').const_mul 2).congr_deriv (by dsimp [r]; field_simp [hr.ne'])
  have hcomp := (hasDerivAt_psi (by linarith : 0 < 1 + 2 * r) (by linarith : 0 < 1 - 2 * r)).comp q hs_d; exact hcomp.congr_deriv (by unfold dgphi; dsimp [r]; ring)
private lemma hasDerivAt_dgphi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) : HasDerivAt dgphi ((1 - artanh (2 * √(q - q ^ 2)) / (2 * √(q - q ^ 2))) / (q - q ^ 2)) q := by
  set r : ℝ := √(q - q ^ 2); have hqq : 0 < q - q ^ 2 := by nlinarith
  have hr : 0 < r := sqrt_pos.mpr hqq; have hr2 : r ^ 2 = q - q ^ 2 := sq_sqrt hqq.le; have h1m2q : 0 < 1 - 2 * q := by linarith
  have h2r_lt : 2 * r < 1 := by
    have : (2 * r) ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith
  have hq_d : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * q) q := (hasDerivAt_id' q).sub (by simpa using hasDerivAt_pow 2 q)
  have hr_d : HasDerivAt (fun t => √(t - t ^ 2)) ((1 - 2 * q) / (2 * r)) q := hq_d.sqrt hqq.ne'
  have hs_d : HasDerivAt (fun t => 2 * √(t - t ^ 2)) ((1 - 2 * q) / r) q := (hr_d.const_mul 2).congr_deriv (by field_simp [hr.ne'])
  have hA : HasDerivAt (fun t => (1 - 2 * t) / √(t - t ^ 2)) (-(1 / (2 * r ^ 3))) q := by
    have hnum : HasDerivAt (fun t => 1 - 2 * t) (-2) q := (((hasDerivAt_id' q).const_mul 2).const_sub 1).congr_deriv (by norm_num)
    exact (hnum.div hr_d hr.ne').congr_deriv (by
      have hcalc : (-2 * r - (1 - 2 * q) * ((1 - 2 * q) / (2 * r))) / r ^ 2 = -(1 / (2 * r ^ 3)) := by field_simp [hr.ne']; nlinarith [hr2]
      exact hcalc)
  have hB : HasDerivAt (fun t => artanh (2 * √(t - t ^ 2))) (1 / ((1 - 2 * q) * r)) q := by
    have hcomp := (hasDerivAt_artanh (by linarith : 0 < 1 + 2 * r) (by linarith : 0 < 1 - 2 * r)).comp q hs_d
    have hsq : 1 - (2 * r) ^ 2 = (1 - 2 * q) ^ 2 := by nlinarith [hr2]
    exact hcomp.congr_deriv (by rw [hsq]; field_simp [h1m2q.ne', hr.ne'])
  have hmul := hA.mul hB; change HasDerivAt dgphi _ q at hmul
  exact hmul.congr_deriv (by
    change -(1 / (2 * r ^ 3)) * artanh (2 * r) + (1 - 2 * q) / r * (1 / ((1 - 2 * q) * r)) = (1 - artanh (2 * r) / (2 * r)) / (q - q ^ 2)
    rw [← hr2]; field_simp [hr.ne', h1m2q.ne']; ring)
private lemma strictConcaveOn_of_symm_half {f df : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 1)) (hsymm : ∀ q, f (1 - q) = f q)
    (hderiv : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (df q) q)
    (hpos : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < df q)
    (hanti : StrictAntiOn df (Set.Ioo 0 (1 / 2))) :
    StrictConcaveOn ℝ (Set.Icc 0 1) f := by
  have hmono : StrictMonoOn f (Set.Icc 0 (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
      (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
      fun q hq => by rw [interior_Icc] at hq; rw [(hderiv q hq).deriv]; exact hpos q hq
  have hhalf : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) (1 / 2) → v ∈ Set.Icc (0 : ℝ) (1 / 2) → u < v →
      ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 → p * f u + q * f v < f (p * u + q * v) := by
    intro u v hu hv huv p q hp hq hpq; set m : ℝ := p * u + q * v
    have hum : u < m := by
      have : u = p * u + q * u := by rw [← add_mul, hpq, one_mul]
      dsimp [m]; nlinarith
    have hmv : m < v := by
      have : v = p * v + q * v := by rw [← add_mul, hpq, one_mul]
      dsimp [m]; nlinarith
    have hm_pos : 0 < m := lt_of_le_of_lt hu.1 hum; have hm_lt : m < 1 / 2 := lt_of_lt_of_le hmv hv.2
    obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope f df hum
      (hcont.mono fun t ht => ⟨le_trans hu.1 ht.1, by linarith [ht.2, hv.2]⟩)
      fun t ht => hderiv t ⟨lt_of_le_of_lt hu.1 ht.1, lt_trans ht.2 hm_lt⟩
    obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope f df hmv
      (hcont.mono fun t ht => ⟨by linarith [hu.1, ht.1], by linarith [ht.2, hv.2]⟩)
      fun t ht => hderiv t ⟨lt_trans hm_pos ht.1, lt_of_lt_of_le ht.2 hv.2⟩
    have hlt := hanti ⟨lt_of_le_of_lt hu.1 hc1.1, lt_trans hc1.2 hm_lt⟩
      ⟨lt_trans hm_pos hc2.1, lt_of_lt_of_le hc2.2 hv.2⟩ (lt_trans hc1.2 hc2.1)
    rw [hs1, hs2, div_lt_div_iff₀ (sub_pos.mpr hmv) (sub_pos.mpr hum)] at hlt; have hmx : m - u = q * (v - u) := by dsimp [m]; nlinarith
    have hvm : v - m = p * (v - u) := by dsimp [m]; nlinarith
    rw [hmx, hvm] at hlt; have hvu : 0 < v - u := sub_pos.mpr huv; have h2 : (p * f u + q * f v) * (v - u) < ((p + q) * f m) * (v - u) := by linarith
    rw [hpq, one_mul] at h2; nlinarith
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hmain : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u < v → ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 → p * f u + q * f v < f (p * u + q * v) := by
    intro u v hu hv huv p q hp hq hpq; by_cases hv12 : v ≤ 1 / 2
    · exact hhalf u v ⟨hu.1, le_trans huv.le hv12⟩ ⟨hv.1, hv12⟩ huv p q hp hq hpq
    · by_cases hu12 : 1 / 2 ≤ u
      · have h1 := hhalf (1 - v) (1 - u) ⟨by linarith [hv.2], by linarith⟩ ⟨by linarith [hu.2], by linarith⟩
          (by linarith) q p hq hp (by linarith)
        rw [hsymm v, hsymm u] at h1; have heq : q * (1 - v) + p * (1 - u) = 1 - (p * u + q * v) := by nlinarith
        rw [heq, hsymm] at h1; linarith
      · push Not at hv12 hu12; set m : ℝ := p * u + q * v; set m' : ℝ := p * u + q * (1 - v); have hm'_nn : 0 ≤ m' := by dsimp [m']; nlinarith [hu.1, hv.2]
        have hm'_le_m : m' ≤ m := by dsimp [m, m']; nlinarith
        have hm'_le_1mm : m' ≤ 1 - m := by dsimp [m, m']; nlinarith
        have hm_mono : f m' ≤ f m := by
          by_cases hm12 : m ≤ 1 / 2
          · exact hmono.monotoneOn ⟨hm'_nn, le_trans hm'_le_m hm12⟩ ⟨by linarith, hm12⟩ hm'_le_m
          · have h1mm : 1 - m ≤ 1 / 2 := by linarith
            have h1mm_nn : 0 ≤ 1 - m := by dsimp [m]; nlinarith [hu.2, hv.2]
            have := hmono.monotoneOn ⟨hm'_nn, le_trans hm'_le_1mm h1mm⟩ ⟨h1mm_nn, h1mm⟩ hm'_le_1mm; rwa [hsymm] at this
        rcases lt_trichotomy u (1 - v) with h1 | h1 | h1
        · exact lt_of_lt_of_le (by simpa [hsymm v] using hhalf u (1 - v) ⟨hu.1, hu12.le⟩ ⟨by linarith [hv.2], by linarith⟩ h1 p q hp hq hpq) hm_mono
        · have hv_eq : v = 1 - u := by linarith
          have hf_eq : p * f u + q * f v = f u := by rw [hv_eq, hsymm, ← add_mul, hpq, one_mul]
          rw [hf_eq]; by_cases hm12 : m ≤ 1 / 2
          · have hum : u < m := by dsimp [m]; rw [hv_eq]; nlinarith
            exact hmono ⟨hu.1, hu12.le⟩ ⟨by linarith [hu.1], hm12⟩ hum
          · have hu1mm : u < 1 - m := by dsimp [m]; rw [hv_eq]; nlinarith
            have h1mm_nn : 0 ≤ 1 - m := by dsimp [m]; nlinarith [hu.2, hv.2]
            have := hmono ⟨hu.1, hu12.le⟩ ⟨h1mm_nn, by linarith⟩ hu1mm
            rwa [hsymm] at this
        · have h2 := hhalf (1 - v) u ⟨by linarith [hv.2], by linarith⟩ ⟨hu.1, hu12.le⟩ h1 q p hq hp (by linarith)
          rw [hsymm v] at h2; have hm'_eq : q * (1 - v) + p * u = m' := by dsimp [m']; ring
          rw [hm'_eq] at h2; linarith
  rcases lt_or_gt_of_ne hxy with h1 | h1
  · exact hmain x y hx hy h1 a b ha hb hab
  · rw [add_comm (a * x), add_comm (a * f x)]; exact hmain y x hy hx h1 b a hb ha (by linarith)
private lemma h2_continuousOn : ContinuousOn h2 (Set.Icc 0 1) :=
  continuous_negMulLog.continuousOn.add
    (continuous_negMulLog.continuousOn.comp (continuousOn_const.sub continuousOn_id) fun _ _ => Set.mem_univ _)
private lemma gphi_continuousOn : ContinuousOn gphi (Set.Icc 0 1) := by
  unfold gphi psi; refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.add ?_ ?_)) 2
  · exact continuous_negMulLog.continuousOn.comp
      (continuousOn_const.add (continuousOn_const.mul (Continuous.continuousOn (by fun_prop)))) fun _ _ => Set.mem_univ _
  · exact continuous_negMulLog.continuousOn.comp
      (continuousOn_const.sub (continuousOn_const.mul (Continuous.continuousOn (by fun_prop)))) fun _ _ => Set.mem_univ _
private lemma h2_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) h2 := by
  refine strictConcaveOn_of_symm_half h2_continuousOn (fun q => by unfold h2; ring_nf)
    (fun q hq => hasDerivAt_h2 hq.1 (by linarith [hq.2]))
    (fun q hq => sub_pos.mpr (log_lt_log hq.1 (by linarith [hq.2]))) ?_
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 2))
    (fun q hq => (hasDerivAt_dh2 hq.1 (by linarith [hq.2])).continuousAt.continuousWithinAt) fun q hq => ?_
  rw [interior_Ioo] at hq; rw [(hasDerivAt_dh2 hq.1 (by linarith [hq.2])).deriv]; exact neg_neg_of_pos (div_pos one_pos (by nlinarith [hq.1, hq.2]))
private lemma ufn_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) ufn := by
  let du : ℝ → ℝ := fun q => log (1 - q) - log q - 2 * (1 - 2 * q)
  have hdu : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt ufn (du q) q := fun q hq => by
    have hq_d : HasDerivAt (fun t => 2 * (t - t ^ 2)) (2 * (1 - 2 * q)) q := ((hasDerivAt_id' q).sub (by simpa using hasDerivAt_pow 2 q)).const_mul 2
    exact (hasDerivAt_h2 hq.1 (by linarith [hq.2])).sub hq_d
  have hd2u : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt du (-(1 - 2 * q) ^ 2 / (q - q ^ 2)) q := fun q hq => by
    have h1 := hasDerivAt_dh2 hq.1 (by linarith [hq.2])
    have h2' : HasDerivAt (fun t => 2 * (1 - 2 * t)) (-4) q := ((((hasDerivAt_id' q).const_mul 2).const_sub 1).const_mul 2).congr_deriv (by norm_num)
    have hqq : q - q ^ 2 ≠ 0 := by nlinarith [hq.1, hq.2]
    exact (h1.sub h2').congr_deriv (by
      apply mul_right_cancel₀ hqq; rw [div_mul_cancel₀ _ hqq, sub_mul, neg_mul, div_mul_cancel₀ _ hqq]; ring)
  have hanti : StrictAntiOn du (Set.Ioo 0 (1 / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 2))
      (fun q hq => (hd2u q hq).continuousAt.continuousWithinAt) fun q hq => by
        rw [interior_Ioo] at hq; rw [(hd2u q hq).deriv]; have h1 : 0 < (1 - 2 * q) ^ 2 := sq_pos_of_pos (by linarith [hq.2])
        have h2 : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos h1) h2
  have hpos : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < du q := fun q hq => by
    have hd_half : du (1 / 2) = 0 := by dsimp [du]; norm_num
    have hanti' : StrictAntiOn du (Set.Ioc q (1 / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc q (1 / 2)) ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (by fun_prop)
        · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht => by linarith [ht.2]
        · exact ContinuousOn.log continuousOn_id fun t ht => by linarith [hq.1, ht.1]
      · intro t ht; rw [interior_Ioc] at ht; rw [(hd2u t ⟨lt_trans hq.1 ht.1, ht.2⟩).deriv]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos (by linarith [ht.2]))) (by nlinarith [hq.1, ht.1, ht.2])
    have hq_mid : (q + 1 / 2) / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have h1 := hanti hq hq_mid (by linarith [hq.2])
    have h2 := hanti' (a := (q + 1 / 2) / 2) (b := 1 / 2) ⟨by linarith [hq.2], by linarith [hq.2]⟩ ⟨hq.2, le_rfl⟩ (by linarith [hq.2])
    linarith
  refine strictConcaveOn_of_symm_half (h2_continuousOn.sub (by fun_prop))
    (fun q => by unfold ufn h2; ring_nf) hdu hpos hanti
private lemma gphi_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) gphi := by
  have hanti : StrictAntiOn dgphi (Set.Ioo 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (1 / 2))
      (fun q hq => (hasDerivAt_dgphi hq.1 hq.2).continuousAt.continuousWithinAt) fun q hq => ?_
    rw [interior_Ioo] at hq; rw [(hasDerivAt_dgphi hq.1 hq.2).deriv]; have hqq : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hr : 0 < √(q - q ^ 2) := sqrt_pos.mpr hqq
    have h2r_lt : 2 * √(q - q ^ 2) < 1 := by
      have : (2 * √(q - q ^ 2)) ^ 2 < 1 ^ 2 := by rw [mul_pow, sq_sqrt hqq.le]; nlinarith [hq.1, hq.2]
      nlinarith
    have hart := artanh_gt_self (by positivity : 0 < 2 * √(q - q ^ 2)) h2r_lt
    have hdiv : 1 < artanh (2 * √(q - q ^ 2)) / (2 * √(q - q ^ 2)) := (one_lt_div (by positivity)).mpr hart; exact div_neg_of_neg_of_pos (by linarith) hqq
  have hpos : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < dgphi q := fun q hq => by
    unfold dgphi; have hqq : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hr : 0 < √(q - q ^ 2) := sqrt_pos.mpr hqq
    have h2r_lt : 2 * √(q - q ^ 2) < 1 := by
      have : (2 * √(q - q ^ 2)) ^ 2 < 1 ^ 2 := by rw [mul_pow, sq_sqrt hqq.le]; nlinarith [hq.1, hq.2]
      nlinarith
    exact mul_pos (div_pos (by linarith [hq.2]) hr) (lt_trans (by positivity) (artanh_gt_self (by positivity) h2r_lt))
  refine strictConcaveOn_of_symm_half gphi_continuousOn
    (fun q => by unfold gphi; congr 2; ring) (fun q hq => hasDerivAt_gphi hq.1 hq.2) hpos hanti
private lemma vfn_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc 0 1) vfn := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 := h2_strictConcaveOn.2 hx hy hxy ha hb hab; have h2 := gphi_strictConcaveOn.2 hx hy hxy ha hb hab; simp only [smul_eq_mul, vfn] at h1 h2 ⊢; linarith
private lemma ufn_le_negMulLog {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) : ufn m ≤ negMulLog m := by
  have hk : 0 ≤ 2 * m + log (1 - m) := by
    let k : ℝ → ℝ := fun t => 2 * t + log (1 - t)
    have hdk : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt k ((1 - 2 * t) / (1 - t)) t := fun t ht => by
      have h1t : 0 < 1 - t := by linarith [ht.2]
      exact (((hasDerivAt_id' t).const_mul 2).add (((hasDerivAt_id' t).const_sub 1).log h1t.ne')).congr_deriv
        (by field_simp [h1t.ne']; ring)
    have hmono : MonotoneOn k (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((continuousOn_const.mul continuousOn_id).add
          (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht => by linarith [ht.2]))
        (fun t ht => by rw [interior_Icc] at ht; exact (hdk t ht).differentiableAt.differentiableWithinAt)
        fun t ht => by rw [interior_Icc] at ht; rw [(hdk t ht).deriv]; exact div_nonneg (by linarith [ht.2]) (by linarith [ht.2])
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hm0, hm1⟩ hm0
    dsimp [k] at this; simp at this; exact this
  unfold ufn h2 negMulLog; have : -(m * log m) + -((1 - m) * log (1 - m)) - 2 * (m - m ^ 2) - -(m * log m) = -(1 - m) * (2 * m + log (1 - m)) := by ring
  nlinarith
private lemma vfn_le_four_negMulLog {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / 2) : vfn m ≤ 4 * negMulLog m := by
  let F : ℝ → ℝ := fun q => 4 * negMulLog q - vfn q
  let dF : ℝ → ℝ := fun q => -3 * log q - log (1 - q) - 4 - dgphi q
  let α : ℝ → ℝ := fun q => artanh (2 * √(q - q ^ 2)) / (2 * √(q - q ^ 2) * (1 - q))
  have hF0 : F 0 = 0 := by simp [F, vfn, h2, gphi, psi, negMulLog]
  have hF12 : F (1 / 2) = 0 := by
    dsimp [F, vfn, h2, gphi, psi]; have h1 : (1 / 2 : ℝ) - (1 / 2) ^ 2 = (1 / 2) ^ 2 := by norm_num
    rw [h1, sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num [negMulLog]; rw [one_div, log_inv]; ring
  have hcont : ContinuousOn F (Set.Icc 0 (1 / 2)) :=
    (continuousOn_const.mul continuous_negMulLog.continuousOn).sub
      ((h2_continuousOn.add gphi_continuousOn).mono fun q hq => ⟨hq.1, by linarith [hq.2]⟩)
  have hdF : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt F (dF q) q := fun q hq => by
    have hL : HasDerivAt (fun t => 4 * negMulLog t) (-4 * (log q + 1)) q := by
      have hm := (hasDerivAt_id' q).mul (hasDerivAt_log hq.1.ne'); have heq : (fun t => 4 * negMulLog t) = fun t => -4 * (t * log t) := by ext t; unfold negMulLog; ring
      rw [heq]; exact (hm.const_mul (-4)).congr_deriv (by field_simp [hq.1.ne'])
    have hv := (hasDerivAt_h2 hq.1 (by linarith [hq.2])).add (hasDerivAt_gphi hq.1 hq.2); exact (hL.sub hv).congr_deriv (by dsimp [dF]; ring)
  have hd2F : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt dF ((α q - 4) / q) q := fun q hq => by
    have h1q : 0 < 1 - q := by linarith [hq.2]
    have hqq : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
    have h1 : HasDerivAt (fun t => -3 * log t) (-3 / q) q := ((hasDerivAt_log hq.1.ne').const_mul (-3)).congr_deriv (by field_simp [hq.1.ne'])
    have h2' : HasDerivAt (fun t => log (1 - t)) (-1 / (1 - q)) q := ((hasDerivAt_id' q).const_sub 1).log h1q.ne'
    have h3 := ((h1.sub h2').sub (hasDerivAt_const q 4)).sub (hasDerivAt_dgphi hq.1 hq.2)
    exact h3.congr_deriv (by
      dsimp [α]; have hr : 0 < √(q - q ^ 2) := sqrt_pos.mpr hqq; have hfac : q - q ^ 2 = q * (1 - q) := by ring
      rw [hfac]; field_simp [hq.1.ne', h1q.ne', hr.ne']; ring)
  have hα_mono : StrictMonoOn α (Set.Ioo 0 (1 / 2)) := fun a ha b hb hab => by
    have hsa_pos : 0 < 2 * √(a - a ^ 2) := by positivity [sqrt_pos.mpr (by nlinarith [ha.1, ha.2] : 0 < a - a ^ 2)]
    have hsb_lt : 2 * √(b - b ^ 2) < 1 := by
      have : (2 * √(b - b ^ 2)) ^ 2 < 1 ^ 2 := by rw [mul_pow, sq_sqrt (by nlinarith [hb.1, hb.2] : 0 ≤ b - b ^ 2)]; nlinarith [hb.1, hb.2]
      nlinarith
    have hs_lt : 2 * √(a - a ^ 2) < 2 * √(b - b ^ 2) := by
      have : a - a ^ 2 < b - b ^ 2 := by nlinarith [ha.1, ha.2, hb.1, hb.2]
      linarith [sqrt_lt_sqrt (by nlinarith [ha.1, ha.2]) this]
    have h1 := artanh_div_strictMono ⟨hsa_pos, lt_trans hs_lt hsb_lt⟩ ⟨lt_trans hsa_pos hs_lt, hsb_lt⟩ hs_lt; have h1a : 0 < 1 - a := by linarith [ha.2]
    have h1b : 0 < 1 - b := by linarith [hb.2]
    have hinv : (1 - a)⁻¹ < (1 - b)⁻¹ := (inv_lt_inv₀ h1a h1b).mpr (by linarith)
    have hpos1 : 0 < artanh (2 * √(a - a ^ 2)) / (2 * √(a - a ^ 2)) := div_pos (lt_trans hsa_pos (artanh_gt_self hsa_pos (lt_trans hs_lt hsb_lt))) hsa_pos; dsimp [α]
    have hdiv : ∀ x y z : ℝ, x / (y * z) = (x / y) * z⁻¹ := fun x y z => by rw [div_mul_eq_div_div, div_eq_mul_inv]
    rw [hdiv _ (2 * √(a - a ^ 2)) (1 - a), hdiv _ (2 * √(b - b ^ 2)) (1 - b)]; exact mul_lt_mul'' h1 hinv hpos1.le (inv_nonneg.mpr h1a.le)
  suffices hF_nn : 0 ≤ F m by dsimp [F] at hF_nn; linarith
  by_contra hneg; push Not at hneg
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn ⟨m, ⟨hm0, hm1⟩⟩ hcont; have hFc_neg : F c < 0 := lt_of_le_of_lt (hc_min ⟨hm0, hm1⟩) hneg
  have hc0 : 0 < c := lt_of_le_of_ne hc_mem.1 fun h => by rw [← h, hF0] at hFc_neg; linarith
  have hc12 : c < 1 / 2 := lt_of_le_of_ne hc_mem.2 fun h => by rw [h, hF12] at hFc_neg; linarith
  have hdFc0 : dF c = 0 := by
    have hloc : IsLocalMin F c := hc_min.isLocalMin (Icc_mem_nhds hc0 hc12); have h1 := hloc.deriv_eq_zero; rw [(hdF c ⟨hc0, hc12⟩).deriv] at h1; exact h1
  by_cases hα4 : 4 ≤ α c
  · have hmono : MonotoneOn dF (Set.Ico c (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Ico c (1 / 2))
        (fun t ht => (hd2F t ⟨lt_of_lt_of_le hc0 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Ico] at ht; exact (hd2F t ⟨lt_trans hc0 ht.1, ht.2⟩).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Ico] at ht; rw [(hd2F t ⟨lt_trans hc0 ht.1, ht.2⟩).deriv]
          have hαt : 4 ≤ α t := le_trans hα4 (hα_mono ⟨hc0, hc12⟩ ⟨lt_trans hc0 ht.1, ht.2⟩ ht.1).le; exact div_nonneg (by linarith) (lt_trans hc0 ht.1).le
    have hlog2_lt : log 2 < 1 := (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    have hcont_lin : ContinuousAt (fun x : ℝ => -3 * log x - log (1 - x) - 4) (1 / 2) := by
      have h1 : ContinuousAt (fun x : ℝ => -3 * log x) (1 / 2) := continuousAt_const.mul (continuousAt_log (by norm_num))
      have h2' : ContinuousAt (fun x : ℝ => log (1 - x)) (1 / 2) := (continuousAt_log (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0)).comp (continuousAt_const.sub continuousAt_id)
      exact (h1.sub h2').sub continuousAt_const
    have hval12 : -3 * log (1 / 2 : ℝ) - log (1 - 1 / 2) - 4 < 0 := by norm_num; rw [one_div, log_inv]; linarith
    have hev := (hcont_lin.eventually (gt_mem_nhds hval12)).and (Ioi_mem_nhds hc12)
    obtain ⟨x, hx_lt, hx_neg, hx_gt⟩ : ∃ x : ℝ, x < 1 / 2 ∧ (-3 * log x - log (1 - x) - 4 < 0) ∧ c < x := by
      have hmem : {x : ℝ | -3 * log x - log (1 - x) - 4 < 0 ∧ c < x} ∈ nhds (1 / 2 : ℝ) := hev
      rw [Metric.mem_nhds_iff] at hmem; obtain ⟨δ, hδ, hball⟩ := hmem; let x := 1 / 2 - min (δ / 2) ((1 / 2 - c) / 2)
      have hx_in : x ∈ Metric.ball (1 / 2 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have : 0 < min (δ / 2) ((1 / 2 - c) / 2) := lt_min (by linarith) (by linarith)
        have : min (δ / 2) ((1 / 2 - c) / 2) ≤ δ / 2 := min_le_left _ _; dsimp [x]; constructor <;> linarith
      have hx_props := hball hx_in
      refine ⟨x, ?_, hx_props.1, hx_props.2⟩
      have : 0 < min (δ / 2) ((1 / 2 - c) / 2) := lt_min (by linarith) (by linarith); dsimp [x]; linarith
    have hdg_nn : 0 ≤ dgphi x := by
      unfold dgphi; have hqq : 0 < x - x ^ 2 := by nlinarith [hc0, hx_gt, hx_lt]
      have hr : 0 < √(x - x ^ 2) := sqrt_pos.mpr hqq
      have h2r_lt : 2 * √(x - x ^ 2) < 1 := by
        have : (2 * √(x - x ^ 2)) ^ 2 < 1 ^ 2 := by rw [mul_pow, sq_sqrt hqq.le]; nlinarith [hc0, hx_gt, hx_lt]
        nlinarith
      exact mul_nonneg (div_nonneg (by linarith) hr.le) (lt_trans (by positivity) (artanh_gt_self (by positivity) h2r_lt)).le
    have hdFx_neg : dF x < 0 := by dsimp [dF]; linarith
    have hle := hmono ⟨le_rfl, hc12⟩ ⟨hx_gt.le, hx_lt⟩ hx_gt.le; linarith
  · push Not at hα4
    have hanti : AntitoneOn dF (Set.Ioc 0 c) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 c)
        (fun t ht => (hd2F t ⟨ht.1, lt_of_le_of_lt ht.2 hc12⟩).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Ioc] at ht; exact (hd2F t ⟨ht.1, lt_trans ht.2 hc12⟩).differentiableAt.differentiableWithinAt)
        fun t ht => by
          rw [interior_Ioc] at ht; rw [(hd2F t ⟨ht.1, lt_trans ht.2 hc12⟩).deriv]
          have hαt : α t < 4 := lt_trans (hα_mono ⟨ht.1, lt_trans ht.2 hc12⟩ ⟨hc0, hc12⟩ ht.2) hα4; exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le
    have hF_mono : MonotoneOn F (Set.Icc 0 c) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 c) (hcont.mono (Set.Icc_subset_Icc_right hc12.le))
        (fun t ht => by rw [interior_Icc] at ht; exact (hdF t ⟨ht.1, lt_trans ht.2 hc12⟩).differentiableAt.differentiableWithinAt)
        fun t ht => by rw [interior_Icc] at ht; rw [(hdF t ⟨ht.1, lt_trans ht.2 hc12⟩).deriv]; have := hanti ⟨ht.1, ht.2.le⟩ ⟨hc0, le_rfl⟩ ht.2.le; linarith
    have := hF_mono ⟨le_rfl, hc0.le⟩ ⟨hc0.le, le_rfl⟩ hc0.le; linarith
private lemma gphi_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : gphi q ≤ 2 * q := by
  by_cases hq12 : q ≤ 1 / 2
  · have hdg_le : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), dgphi t ≤ 2 := fun t ht => by
      set s : ℝ := 2 * √(t - t ^ 2); have hqq : 0 < t - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hs0 : 0 < s := by positivity [sqrt_pos.mpr hqq]
      have hs1 : s < 1 := by
        have : s ^ 2 < 1 ^ 2 := by dsimp [s]; rw [mul_pow, sq_sqrt hqq.le]; nlinarith [ht.1, ht.2]
        nlinarith
      have h1ms2 : 1 - s ^ 2 = (1 - 2 * t) ^ 2 := by dsimp [s]; rw [mul_pow, sq_sqrt hqq.le]; ring
      have hsqrt_eq : √(1 - s ^ 2) = 1 - 2 * t := by rw [h1ms2, sqrt_sq (by linarith [ht.2])]
      have haux : ∀ u ∈ Set.Icc (0 : ℝ) s, 1 ≤ √(1 - u ^ 2) + u * artanh u := fun u hu => by
        let k : ℝ → ℝ := fun x => √(1 - x ^ 2) + x * artanh x
        have hdk : ∀ x ∈ Set.Ioo (0 : ℝ) s, HasDerivAt k (-x / √(1 - x ^ 2) + (artanh x + x / (1 - x ^ 2))) x := fun x hx => by
          have hx1 : x < 1 := lt_trans hx.2 hs1; have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
          have hd1 : HasDerivAt (fun y => √(1 - y ^ 2)) (-x / √(1 - x ^ 2)) x := by
            have h := (((hasDerivAt_pow 2 x).const_sub 1).sqrt h1x2.ne')
            exact h.congr_deriv (by have : 0 < √(1 - x ^ 2) := sqrt_pos.mpr h1x2; field_simp [this.ne']; ring)
          have hd2 : HasDerivAt (fun y => y * artanh y) (artanh x + x / (1 - x ^ 2)) x := by
            have h := (hasDerivAt_id' x).mul (hasDerivAt_artanh (by linarith [hx.1]) (by linarith)); exact h.congr_deriv (by ring)
          exact hd1.add hd2
        have hcont_k : ContinuousOn k (Set.Icc 0 s) := by
          refine (Continuous.continuousOn (by fun_prop)).add (continuousOn_id.mul ?_)
          refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
          · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by linarith [hx.1]
          · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx => by linarith [hx.2, hs1]
        have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont_k
          (fun x hx => by rw [interior_Icc] at hx; exact (hdk x hx).differentiableAt.differentiableWithinAt)
          fun x hx => by
            rw [interior_Icc] at hx; rw [(hdk x hx).deriv]; have hx1 : x < 1 := lt_trans hx.2 hs1; have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
            have hsq_le : 1 - x ^ 2 ≤ √(1 - x ^ 2) := by
              have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_sqrt h1x2.le, sqrt_nonneg (1 - x ^ 2)]
            have hdiv : x / √(1 - x ^ 2) ≤ x / (1 - x ^ 2) := div_le_div_of_nonneg_left hx.1.le h1x2 hsq_le
            have hart_nn : 0 ≤ artanh x := le_trans hx.1.le (artanh_gt_self hx.1 hx1).le; have hneg_eq : -x / √(1 - x ^ 2) = -(x / √(1 - x ^ 2)) := neg_div _ _
            linarith
        have h0 := hm ⟨le_rfl, hs0.le⟩ hu hu.1; have hk0 : k 0 = 1 := by simp [k, artanh]
        dsimp [k] at h0; rw [show √(1 - 0 ^ 2) + 0 * artanh 0 = 1 from hk0] at h0; exact h0
      have hmain_s : √(1 - s ^ 2) * artanh s ≤ s := by
        let w : ℝ → ℝ := fun u => u - √(1 - u ^ 2) * artanh u
        have hdw : ∀ u ∈ Set.Ioo (0 : ℝ) s, HasDerivAt w ((√(1 - u ^ 2) + u * artanh u - 1) / √(1 - u ^ 2)) u := fun u hu => by
          have hu1 : u < 1 := lt_trans hu.2 hs1; have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1]
          have hsr : 0 < √(1 - u ^ 2) := sqrt_pos.mpr h1u2
          have hd1 : HasDerivAt (fun y => √(1 - y ^ 2)) (-u / √(1 - u ^ 2)) u :=
            (((hasDerivAt_pow 2 u).const_sub 1).sqrt h1u2.ne').congr_deriv (by field_simp [hsr.ne']; ring)
          have hd2 := hasDerivAt_artanh (by linarith [hu.1] : 0 < 1 + u) (by linarith [hu1] : 0 < 1 - u)
          exact ((hasDerivAt_id' u).sub (hd1.mul hd2)).congr_deriv (by
            have hsq := sq_sqrt h1u2.le; field_simp [hsr.ne', h1u2.ne']; nlinarith)
        have hcont_w : ContinuousOn w (Set.Icc 0 s) := by
          refine continuousOn_id.sub ((Continuous.continuousOn (by fun_prop)).mul ?_)
          refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
          · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx => by linarith [hx.1]
          · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx => by linarith [hx.2, hs1]
        have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont_w
          (fun u hu => by rw [interior_Icc] at hu; exact (hdw u hu).differentiableAt.differentiableWithinAt)
          fun u hu => by rw [interior_Icc] at hu; rw [(hdw u hu).deriv]; exact div_nonneg (by linarith [haux u ⟨hu.1.le, hu.2.le⟩]) (sqrt_nonneg _)
        have h0 := hm ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ hs0.le; have hw0 : w 0 = 0 := by simp [w, artanh]
        dsimp [w] at h0; rw [show 0 - √(1 - 0 ^ 2) * artanh 0 = 0 from hw0] at h0; linarith
      rw [hsqrt_eq] at hmain_s; unfold dgphi; have hr : 0 < √(t - t ^ 2) := sqrt_pos.mpr hqq; rw [div_mul_eq_mul_div, div_le_iff₀ hr]; dsimp [s] at hmain_s; linarith
    have hdf : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt (fun x => 2 * x - gphi x) (2 - dgphi t) t := fun t ht =>
      (((hasDerivAt_id' t).const_mul 2).sub (hasDerivAt_gphi ht.1 ht.2)).congr_deriv (by ring)
    have hm : MonotoneOn (fun t => 2 * t - gphi t) (Set.Icc 0 (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((continuousOn_const.mul continuousOn_id).sub (gphi_continuousOn.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
        (fun t ht => by rw [interior_Icc] at ht; exact (hdf t ht).differentiableAt.differentiableWithinAt)
        fun t ht => by rw [interior_Icc] at ht; rw [(hdf t ht).deriv]; linarith [hdg_le t ht]
    have h0 := hm ⟨le_rfl, by norm_num⟩ ⟨hq0, hq12⟩ hq0
    have hg0 : gphi 0 = 0 := by simp [gphi, psi, negMulLog]
    dsimp only at h0; rw [hg0] at h0; linarith
  · push Not at hq12
    have hle : gphi q ≤ log 2 := by
      unfold gphi
      have h2r_le : 2 * √(q - q ^ 2) ≤ 1 := by
        have : (2 * √(q - q ^ 2)) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, sq_sqrt (by nlinarith : 0 ≤ q - q ^ 2)]; nlinarith [sq_nonneg (2 * q - 1)]
        nlinarith
      have hm := psi_monoOn ⟨by positivity, h2r_le⟩ ⟨zero_le_one, le_rfl⟩ h2r_le; have hpsi1 : psi 1 = log 2 := by unfold psi negMulLog; norm_num
      linarith
    have hlog2_lt : log 2 < 1 := (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]); linarith
private lemma vfn_le_L_add_three {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : vfn q ≤ negMulLog q + 3 * q := by
  unfold vfn h2; have h1 : negMulLog (1 - q) ≤ q := by linarith [negMulLog_le_one_sub (by linarith : 0 ≤ 1 - q)]
  have h2 := gphi_le_two_mul hq0 hq1; linarith
private lemma Phifn_bounds {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (1 / 2 ≤ q → Phifn q ≤ 2 * log 2 * q) ∧ Phifn q ≤ 2 * log 2 * q + (2 - 2 * log 2) * q ^ 2 := by
  set p := 2 * (q - q ^ 2); have hp0 : 0 ≤ p := by dsimp [p]; nlinarith
  have h1mp_eq : 1 - p = q ^ 2 + (1 - q) ^ 2 := by dsimp [p]; ring
  have h1mp_pos : 0 < 1 - p := by rw [h1mp_eq]; nlinarith [sq_nonneg (2 * q - 1)]
  have hratio_le : p / (1 - p) ≤ 1 := (div_le_one h1mp_pos).mpr (by rw [h1mp_eq]; nlinarith [sq_nonneg (2 * q - 1)])
  have hpsi_le_log2 : psi (p / (1 - p)) ≤ log 2 := by
    have hm := psi_monoOn ⟨div_nonneg hp0 h1mp_pos.le, hratio_le⟩ ⟨zero_le_one, le_rfl⟩ hratio_le; have h1 : psi 1 = log 2 := by unfold psi negMulLog; norm_num
    linarith
  constructor
  · intro hq12
    have h1 : Phifn q ≤ log 2 := by
      unfold Phifn; dsimp only; change (2 * log 2) / 2 * p + (1 - p) * psi (p / (1 - p)) ≤ log 2; have := mul_le_mul_of_nonneg_left hpsi_le_log2 h1mp_pos.le; linarith
    have hlog2 : 0 < log 2 := log_pos one_lt_two; nlinarith
  · set qbar := q ^ 2 / (1 - p); have hqb0 : 0 ≤ qbar := div_nonneg (sq_nonneg q) h1mp_pos.le
    have hqb1 : qbar ≤ 1 := (div_le_one h1mp_pos).mpr (by rw [h1mp_eq]; nlinarith)
    have hrad : 2 * √(qbar - qbar ^ 2) = p / (1 - p) := by
      have h1 : qbar - qbar ^ 2 = (q * (1 - q) / (1 - p)) ^ 2 := by dsimp [qbar]; rw [h1mp_eq]; field_simp [h1mp_pos.ne']; ring
      rw [h1, sqrt_sq (div_nonneg (mul_nonneg hq0 (by linarith)) h1mp_pos.le)]; dsimp [p]; ring
    have hpsi_le : psi (p / (1 - p)) ≤ 2 * qbar := by rw [← hrad]; exact gphi_le_two_mul hqb0 hqb1
    have hmul : (1 - p) * psi (p / (1 - p)) ≤ 2 * q ^ 2 := by
      have := mul_le_mul_of_nonneg_left hpsi_le h1mp_pos.le; have heq : (1 - p) * (2 * qbar) = 2 * q ^ 2 := by dsimp [qbar]; field_simp [h1mp_pos.ne']
      linarith
    unfold Phifn; dsimp only; change (2 * log 2) / 2 * p + (1 - p) * psi (p / (1 - p)) ≤ _; dsimp [p] at hmul ⊢; linarith

/-! ### Part 2: Theorem 1 (`RF-1` & `RF-2` — Zero-Constant `E_piv` Bounds & `R31 Thm 2` Sharpening) -/
private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) ≤ log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0; simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0); let h : ℝ → ℝ := fun x => 2 * x * log 2 - (a + x) * log (a + x) + a * log a + x * log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) - log 2 * (a - b) = h b := by
        dsimp [h]; have habpos : 0 < a + b := by linarith
        rw [log_div (by norm_num) habpos.ne', one_div, one_div, log_inv, log_inv]; ring
      linarith
    have hh0 : h 0 = 0 := by simp [h]
    have hha : h a = 0 := by dsimp [h]; rw [show a + a = 2 * a by ring, log_mul (by norm_num) hapos.ne']; ring
    have hcont : ContinuousOn h (Set.Icc 0 a) :=
      (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).sub
        (continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id)
          (fun _ _ => Set.mem_univ _))).add continuousOn_const |>.add continuous_mul_log.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt h (log (4 * x / (a + x))) x := fun x hx => by
      have hxpos : 0 < x := hx.1; have haxpos : 0 < a + x := by linarith
      have hd1 : HasDerivAt (fun t => 2 * t * log 2) (2 * log 2) x := (((hasDerivAt_id' x).const_mul 2).mul_const (log 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t => (a + t) * log (a + t)) (log (a + x) + 1) x := by
        have ha_add : HasDerivAt (fun t => a + t) 1 x := ((hasDerivAt_const x a).fun_add (hasDerivAt_id' x)).congr_deriv (by ring)
        exact (ha_add.fun_mul (ha_add.log haxpos.ne')).congr_deriv (by field_simp [haxpos.ne'])
      have hd3 : HasDerivAt (fun t => t * log t) (log x + 1) x := ((hasDerivAt_id' x).fun_mul (hasDerivAt_log hxpos.ne')).congr_deriv (by field_simp [hxpos.ne'])
      have htot := ((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * log a))).fun_add hd3
      exact htot.congr_deriv (by
        rw [log_div (by positivity) haxpos.ne', log_mul (by norm_num) hxpos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring)
    have hanti : AntitoneOn h (Set.Icc 0 (a / 3)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 (a / 3))
        (hcont.mono (Set.Icc_subset_Icc_right (by linarith)))
        (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt)
        fun x hx => by
          rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
          exact log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
            ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.2]))
    have hmono : MonotoneOn h (Set.Icc (a / 3) a) :=
      monotoneOn_of_deriv_nonneg (convex_Icc (a / 3) a)
        (hcont.mono (Set.Icc_subset_Icc_left (by linarith)))
        (fun x hx => by rw [interior_Icc] at hx; exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt)
        fun x hx => by
          rw [interior_Icc] at hx; rw [(hderiv x ⟨by linarith [hx.1], hx.2⟩).deriv]; exact log_nonneg ((one_le_div (by linarith [hx.1])).mpr (by linarith [hx.1]))
    rcases le_total b (a / 3) with hle | hge
    · rw [← hh0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨hb0, hle⟩ hb0
    · rw [← hha]; exact hmono ⟨hge, hba⟩ ⟨by linarith, le_rfl⟩ hba
private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 2 * negMulLog (avg fun x => if f x then (1 : ℝ) else 0) ≤ log 2 * dirE (fun x => sgn (f x)) := by
  intro n; induction n with
  | zero =>
    intro f
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]; simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [negMulLog]
  | succ n ih =>
    intro f; let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    set p0 := avg fun y => if f0 y then (1 : ℝ) else 0
    set p1 := avg fun y => if f1 y then (1 : ℝ) else 0
    have hp0_nn : 0 ≤ p0 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp1_nn : 0 ≤ p1 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp_eq : avg (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avg_cons _
    have hdiff_le : |p0 - p1| ≤ avg fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2 := by
      have hsub : p0 - p1 = avg fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0) := by dsimp [p0, p1]; rw [← avg_sub]
      rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity)
      cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * negMulLog ((p0 + p1) / 2) - (negMulLog p0 + negMulLog p1) ≤ log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, negMulLog x = x * log (1 / x) := fun x => by unfold negMulLog; rw [one_div, log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * log (1 / ((p0 + p1) / 2))) = (p0 + p1) * log (2 / (p0 + p1)) := by rw [one_div_div]; ring
      rw [hrew, hrew, hrew, hhalf]; rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; rw [hp_eq, dirE_cons (fun x => sgn (f x))]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlog2; linarith [ih f0, ih f1]
private lemma harper_min {n : ℕ} (b : (Fin n → Bool) → Bool) :
    let q := avg fun x => if b x then (1 : ℝ) else 0
    negMulLog (min q (1 - q)) ≤ 2 * log 2 * dirE (fun x => if b x then (1 : ℝ) else 0) := by
  intro q
  have h1 : ∀ c : (Fin n → Bool) → Bool, negMulLog (avg fun x => if c x then (1 : ℝ) else 0) ≤ 2 * log 2 * dirE (fun x => if c x then (1 : ℝ) else 0) := fun c => by
    have hc := harper_cube n c
    have h4 : dirE (fun x => sgn (c x)) = 4 * dirE (fun x => if c x then (1 : ℝ) else 0) := by
      unfold dirE; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_); unfold di
      cases hb0 : c (update x i false) <;> cases hb1 : c (update x i true) <;> simp [hb0, hb1, sgn] <;> norm_num
    rw [h4] at hc; linarith
  have hnot_avg : avg (fun x => if !b x then (1 : ℝ) else 0) = 1 - q := by
    have hpt : ∀ x, (if !b x then (1 : ℝ) else 0) = 1 - (if b x then (1 : ℝ) else 0) := fun x => by
      cases b x <;> norm_num
    simp_rw [hpt]; rw [avg_sub, avg_const]
  have hnot_dirE : dirE (fun x => if !b x then (1 : ℝ) else 0) = dirE (fun x => if b x then (1 : ℝ) else 0) := by
    unfold dirE; refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => ?_)
    unfold di; cases hb0 : b (update x i false) <;> cases hb1 : b (update x i true) <;> simp [hb0, hb1] <;> norm_num
  rcases le_total q (1 - q) with hle | hge
  · rw [min_eq_left hle]; exact h1 b
  · rw [min_eq_right hge, ← hnot_avg, ← hnot_dirE]; exact h1 (fun x => !b x)
private lemma pair_ent_eq_gphi (a b : ℝ) :
    negMulLog (a ^ 2 + b ^ 2) - (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 =
      (a ^ 2 + b ^ 2) * gphi (b ^ 2 / (a ^ 2 + b ^ 2)) := by
  set r : ℝ := a ^ 2 + b ^ 2; by_cases hr0 : r = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [r, ha, hb, negMulLog]
  have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0); set s : ℝ := 2 * |a * b| / r
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]; rw [div_le_one hr_pos]; rcases le_or_gt 0 (a * b) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (a - b)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (a + b)]
  have hplus_minus : negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2) = negMulLog (r * (1 + s)) + negMulLog (r * (1 - s)) := by
    have hrs : r * s = 2 * |a * b| := mul_div_cancel₀ _ hr_pos.ne'
    rcases le_or_gt 0 (a * b) with h | h
    · rw [abs_of_nonneg h] at hrs; have h1 : (a + b) ^ 2 = r * (1 + s) := by dsimp [r] at hrs ⊢; nlinarith
      have h2 : (a - b) ^ 2 = r * (1 - s) := by dsimp [r] at hrs ⊢; nlinarith
      rw [h1, h2]
    · rw [abs_of_neg h] at hrs; have h1 : (a + b) ^ 2 = r * (1 - s) := by dsimp [r] at hrs ⊢; nlinarith
      have h2 : (a - b) ^ 2 = r * (1 + s) := by dsimp [r] at hrs ⊢; nlinarith
      rw [h1, h2, add_comm]
  have hlhs : negMulLog r - (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 = r * psi s := by
    rw [hplus_minus, negMulLog_mul_pos hr_pos (by linarith), negMulLog_mul_pos hr_pos (by linarith)]; unfold psi negMulLog; ring
  have hs_eq : 2 * √(b ^ 2 / r - (b ^ 2 / r) ^ 2) = s := by
    have h1 : b ^ 2 / r - (b ^ 2 / r) ^ 2 = (|a * b| / r) ^ 2 := by rw [div_pow, div_pow, sq_abs]; dsimp [r]; field_simp [hr_pos.ne']; ring
    rw [h1, sqrt_sq (by positivity)]; dsimp [s]; ring
  rw [hlhs]; unfold gphi; rw [hs_eq]
private lemma single_coord_exact {n : ℕ} (h : (Fin n → Bool) → ℝ) (hh1 : avg (fun x => h x ^ 2) = 1) (i : Fin n) :
    let h0 x := h (update x i false); let h1 x := h (update x i true)
    let M := ∑ T : Finset (Fin n) with i ∉ T, negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2); let Hc := entF h - M; let Ei := M - (entF h0 + entF h1) / 2
    Hc - Ei ≤ ufn (infC h i) ∧ Hc + Ei ≤ vfn (infC h i) ∧ Ei ≤ 2 * infC h i := by
  intro h0 h1 M Hc Ei
  have hfh0 : ∀ S : Finset (Fin n), fh h0 S = if i ∈ S then 0 else fh h S + fh h (insert i S) := fun S => by
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hneg : ∀ x, h0 (fl x i) * chi S (fl x i) = -(h0 x * chi S x) := fun x => by rw [chi_flip, if_pos hi]; unfold h0 fl; simp only [Function.update_idem]; ring
      have h1' : fh h0 S = -fh h0 S := by
        calc fh h0 S = avg fun x => h0 (fl x i) * chi S (fl x i) := (avg_flip i _).symm
          _ = avg fun x => -(h0 x * chi S x) := congrArg avg (funext hneg)
          _ = -fh h0 S := avg_neg_fn _
      linarith
    · rw [if_neg hi]; have hadd : ∀ x, h0 x = (h (update x i false) + h (update x i true)) / 2 + di h i x := fun x => by unfold h0 di; ring
      have havg_g : avg (fun x => ((h (update x i false) + h (update x i true)) / 2) * chi S x) = fh h S := by
        have hind : ∀ x b, chi S (update x i b) = chi S x := fun x b =>
          Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
        have hpair : ∀ x, h x * chi S x + h (fl x i) * chi S (fl x i) = 2 * (((h (update x i false) + h (update x i true)) / 2) * chi S x) := fun x => by
          unfold fl; rw [hind x !(x i)]; cases hxi : x i
          · have hf : update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
            simp [hf]; ring
          · have ht : update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
            simp [ht]; ring
        have h2' : avg (fun x => h x * chi S x) + avg (fun x => h (fl x i) * chi S (fl x i)) =
            avg fun x => 2 * (((h (update x i false) + h (update x i true)) / 2) * chi S x) := by
          rw [← avg_add]; exact congrArg avg (funext hpair)
        rw [avg_flip i (fun x => h x * chi S x), avg_const_mul] at h2'; unfold fh; linarith
      unfold fh; simp_rw [hadd, add_mul]; rw [avg_add, havg_g]; have hdi := fh_di h i S; rw [if_neg hi] at hdi; unfold fh at hdi ⊢; linarith
  have hfh1 : ∀ S : Finset (Fin n), fh h1 S = if i ∈ S then 0 else fh h S - fh h (insert i S) := fun S => by
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have hneg : ∀ x, h1 (fl x i) * chi S (fl x i) = -(h1 x * chi S x) := fun x => by rw [chi_flip, if_pos hi]; unfold h1 fl; simp only [Function.update_idem]; ring
      have h1' : fh h1 S = -fh h1 S := by
        calc fh h1 S = avg fun x => h1 (fl x i) * chi S (fl x i) := (avg_flip i _).symm
          _ = avg fun x => -(h1 x * chi S x) := congrArg avg (funext hneg)
          _ = -fh h1 S := avg_neg_fn _
      linarith
    · rw [if_neg hi]; have hsub : ∀ x, h1 x = h0 x - 2 * di h i x := fun x => by unfold h0 h1 di; ring
      have h0' := hfh0 S; rw [if_neg hi] at h0'; have hdi := fh_di h i S; rw [if_neg hi] at hdi; unfold fh at h0' hdi ⊢; simp_rw [hsub, sub_mul]; rw [avg_sub]
      have h2m : avg (fun x => 2 * di h i x * chi S x) = 2 * avg (fun x => di h i x * chi S x) := by rw [← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
      rw [h2m, h0', hdi]; ring
  set sNot := Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T)
  let r : Finset (Fin n) → ℝ := fun T => fh h T ^ 2 + fh h (insert i T) ^ 2
  let q : Finset (Fin n) → ℝ := fun T => fh h (insert i T) ^ 2 / r T
  have hr_nn : ∀ T ∈ sNot, 0 ≤ r T := fun T _ => by positivity
  have hr_sum : ∑ T ∈ sNot, r T = 1 := by
    rw [← hh1, ← parseval h]; have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S) (fun S => fh h S ^ 2)).symm
    simp only [not_not] at hsp; rw [hsp, sum_filter_insert i (fun S => fh h S ^ 2), ← Finset.sum_add_distrib]
  have hq_mem : ∀ T ∈ sNot, q T ∈ Set.Icc (0 : ℝ) 1 := fun T _ => by
    dsimp [q, r]; refine ⟨by positivity, ?_⟩
    by_cases hr0 : fh h T ^ 2 + fh h (insert i T) ^ 2 = 0
    · rw [hr0, div_zero]; exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hr0))).mpr (by nlinarith)
  have hrq_sum : ∑ T ∈ sNot, r T * q T = infC h i := by
    unfold infC; rw [sum_filter_insert i (fun S => fh h S ^ 2)]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp [r, q]; by_cases hr0 : fh h T ^ 2 + fh h (insert i T) ^ 2 = 0
    · have : fh h (insert i T) ^ 2 = 0 := by nlinarith [sq_nonneg (fh h T), sq_nonneg (fh h (insert i T))]
      rw [hr0, this]; ring
    · field_simp [hr0]
  have hHc_eq : Hc = ∑ T ∈ sNot, r T * h2 (q T) := by
    have hent_sp : entF h = ∑ T ∈ sNot, (negMulLog (fh h T ^ 2) + negMulLog (fh h (insert i T) ^ 2)) := by
      unfold entF
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S)
        (fun S => negMulLog (fh h S ^ 2))).symm
      simp only [not_not] at hsp; rw [hsp, sum_filter_insert i (fun S => negMulLog (fh h S ^ 2)), ← Finset.sum_add_distrib]
    dsimp [Hc, M]; rw [hent_sp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    set a := fh h T ^ 2; set b := fh h (insert i T) ^ 2; have ha : 0 ≤ a := sq_nonneg _; have hb : 0 ≤ b := sq_nonneg _
    dsimp [r, q, h2]; rcases (add_nonneg ha hb).eq_or_lt with hr0 | hrpos
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      change negMulLog a + negMulLog b - negMulLog (a + b) = (a + b) * (negMulLog (b / (a + b)) + negMulLog (1 - b / (a + b))); rw [ha0, hb0]; simp [negMulLog]
    · have h1m : 1 - b / (a + b) = a / (a + b) := by field_simp [hrpos.ne']; ring
      rw [h1m]; unfold negMulLog
      have hta : (a + b) * (-(a / (a + b) * log (a / (a + b)))) = -(a * log a) + a * log (a + b) := by
        rcases ha.eq_or_lt with ha0 | hapos
        · rw [← ha0]; simp
        · rw [log_div hapos.ne' hrpos.ne']; field_simp [hrpos.ne']; ring
      have htb : (a + b) * (-(b / (a + b) * log (b / (a + b)))) = -(b * log b) + b * log (a + b) := by
        rcases hb.eq_or_lt with hb0 | hbpos
        · rw [← hb0]; simp
        · rw [log_div hbpos.ne' hrpos.ne']; field_simp [hrpos.ne']; ring
      linarith
  have hEi_eq : Ei = ∑ T ∈ sNot, r T * gphi (q T) := by
    have hent01 : (entF h0 + entF h1) / 2 = ∑ T ∈ sNot, (negMulLog ((fh h T + fh h (insert i T)) ^ 2) + negMulLog ((fh h T - fh h (insert i T)) ^ 2)) / 2 := by
      unfold entF; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hfh0 S, hfh1 S]; by_cases hi : i ∈ S <;> simp [hi]
    dsimp [Ei, M]; rw [hent01, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun T _ => pair_ent_eq_gphi (fh h T) (fh h (insert i T))
  refine ⟨?_, ?_, ?_⟩
  · have hle : Hc - Ei ≤ ∑ T ∈ sNot, r T * ufn (q T) := by
      rw [hHc_eq, hEi_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun T hT => ?_
      rw [← mul_sub]; refine mul_le_mul_of_nonneg_left ?_ (hr_nn T hT)
      have hq := hq_mem T hT; have hs0 : 0 ≤ 2 * √(q T - q T ^ 2) := by positivity
      have hs1 : 2 * √(q T - q T ^ 2) ≤ 1 := by
        have : (2 * √(q T - q T ^ 2)) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, sq_sqrt (by nlinarith [hq.1, hq.2])]; nlinarith [sq_nonneg (2 * q T - 1)]
        nlinarith
      have hpsi := psi_ge_half_sq hs0 hs1; have hsq : (2 * √(q T - q T ^ 2)) ^ 2 / 2 = 2 * (q T - q T ^ 2) := by rw [mul_pow, sq_sqrt (by nlinarith [hq.1, hq.2])]; ring
      rw [hsq] at hpsi; unfold ufn gphi; linarith
    have hj := ufn_strictConcaveOn.concaveOn.le_map_sum hr_nn hr_sum hq_mem; simp only [smul_eq_mul] at hj; rw [hrq_sum] at hj; exact hle.trans hj
  · have hsum : Hc + Ei = ∑ T ∈ sNot, r T * vfn (q T) := by
      rw [hHc_eq, hEi_eq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun T _ => by unfold vfn; ring
    rw [hsum]; have hj := vfn_strictConcaveOn.concaveOn.le_map_sum hr_nn hr_sum hq_mem; simp only [smul_eq_mul] at hj; rwa [hrq_sum] at hj
  · rw [hEi_eq, ← hrq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    have hq := hq_mem T hT; have hg := gphi_le_two_mul hq.1 hq.2; have := mul_le_mul_of_nonneg_left hg (hr_nn T hT); linarith
private lemma cond_ent_drop {α β γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (p : α × β × γ → ℝ) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∑ t, p t = 1) :
    let pYZ (yz : β × γ) := ∑ x : α, p (x, yz); let pXY (xy : α × β) := ∑ z : γ, p (xy.1, xy.2, z); let pY (y : β) := ∑ x : α, ∑ z : γ, p (x, y, z)
    (∑ t, negMulLog (p t)) - (∑ yz, negMulLog (pYZ yz)) ≤
      (∑ xy, negMulLog (pXY xy)) - (∑ y, negMulLog (pY y)) := by
  intro pYZ pXY pY; have hpYZ_nn : ∀ yz, 0 ≤ pYZ yz := fun yz => Finset.sum_nonneg fun x _ => hp0 _
  have hpXY_nn : ∀ xy, 0 ≤ pXY xy := fun xy => Finset.sum_nonneg fun z _ => hp0 _
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => hp0 _
  let q : α × β × γ → ℝ := fun ⟨x, y, z⟩ => pXY (x, y) * pYZ (y, z) / pY y
  have hq_nn : ∀ t, 0 ≤ q t := fun ⟨x, y, z⟩ => div_nonneg (mul_nonneg (hpXY_nn _) (hpYZ_nn _)) (hpY_nn _)
  have hq_sum : ∑ t : α × β × γ, q t = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ x : α, ∑ yz : β × γ, q (x, yz) = ∑ y : β, ∑ z : γ, ∑ x : α, pXY (x, y) * pYZ (y, z) / pY y := by
      simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    rw [h1]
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
      have hXYpos : 0 < pXY (x, y) := lt_of_lt_of_le hpos (Finset.single_le_sum (fun z' _ => hp0 (x, y, z')) (Finset.mem_univ z))
      have hYpos : 0 < pY y := lt_of_lt_of_le hXYpos
        (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun z' _ => hp0 (x', y, z')) (Finset.mem_univ x))
      have hqpos : 0 < q (x, y, z) := div_pos (mul_pos hXYpos hYZpos) hYpos; have hlog := log_le_sub_one_of_pos (div_pos hqpos hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hlog_eq : log (q (x, y, z) / p (x, y, z)) = log (pXY (x, y)) + log (pYZ (y, z)) - log (pY y) - log (p (x, y, z)) := by
        dsimp [q]; rw [log_div hqpos.ne' hpos.ne', log_div (mul_pos hXYpos hYZpos).ne' hYpos.ne', log_mul hXYpos.ne' hYZpos.ne']
      rw [hlog_eq] at hmul; have hrhs : p (x, y, z) * (q (x, y, z) / p (x, y, z) - 1) = q (x, y, z) - p (x, y, z) := by field_simp [hpos.ne']
      unfold negMulLog; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hpt t
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hq_sum, hp1, sub_self] at hsum
  have hA : ∑ t : α × β × γ, p t * log (pYZ t.2) = -(∑ yz : β × γ, negMulLog (pYZ yz)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [negMulLog, ← Finset.sum_neg_distrib, ← Finset.sum_mul]
    exact Finset.sum_congr rfl fun yz _ => by dsimp [pYZ]; ring
  have hB : ∑ t : α × β × γ, p t * log (pXY (t.1, t.2.1)) = -(∑ xy : α × β, negMulLog (pXY xy)) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; simp only [negMulLog, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; dsimp [pXY]; ring
  have hC : ∑ t : α × β × γ, p t * log (pY t.2.1) = -(∑ y : β, negMulLog (pY y)) := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]; simp only [negMulLog, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by simp_rw [← Finset.sum_mul]; dsimp [pY]; ring
  rw [hA, hB, hC] at hsum; linarith
private lemma han_ineq_finset : ∀ (n : ℕ) (p : Finset (Fin n) → ℝ), (∀ S, 0 ≤ p S) → ∑ S, p S = 1 →
    ∑ i : Fin n, ((∑ S, negMulLog (p S)) - ∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (p S + p (insert i S))) ≤
      ∑ S, negMulLog (p S) := by
  intro n; induction n with
  | zero =>
    intro p _ hp1
    have hfun : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty S
    rw [hfun] at hp1 ⊢; simp at hp1 ⊢; rw [hp1]; simp
  | succ n ih =>
    intro p hp0 hp1
    let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
      { toFun := fun ⟨b, T⟩ => if b then insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩)
          else T.map ⟨Fin.succ, Fin.succ_injective n⟩
        invFun := fun S => (0 ∈ S, S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_injective n h))
        left_inv := fun ⟨b, T⟩ => by ext <;> cases b <;> simp [Finset.mem_preimage]
        right_inv := fun S => by
          ext k; refine Fin.cases ?_ ?_ k
          · by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0]
          · intro j; by_cases h0 : (0 : Fin (n + 1)) ∈ S <;> simp [h0] <;> exact Finset.mem_preimage }
    let q : Finset (Fin n) → ℝ := fun T => p (e (false, T)) + p (e (true, T))
    have hq0 : ∀ T, 0 ≤ q T := fun T => add_nonneg (hp0 _) (hp0 _)
    have hq1 : ∑ T : Finset (Fin n), q T = 1 := by
      rw [← hp1, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]; exact Finset.sum_congr rfl fun T _ => by rw [Fintype.sum_bool]; dsimp [q]; ring
    have hdrop0 : (∑ S : Finset (Fin (n + 1)), if (0 : Fin (n + 1)) ∈ S then 0 else negMulLog (p S + p (insert 0 S))) = ∑ T : Finset (Fin n), negMulLog (q T) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      have htr : ∑ T : Finset (Fin n), (if (0 : Fin (n + 1)) ∈ e (true, T) then 0 else
          negMulLog (p (e (true, T)) + p (insert 0 (e (true, T))))) = 0 := Finset.sum_eq_zero fun T _ => by simp [e]
      have hfa : ∑ T : Finset (Fin n), (if (0 : Fin (n + 1)) ∈ e (false, T) then 0 else
          negMulLog (p (e (false, T)) + p (insert 0 (e (false, T))))) = ∑ T : Finset (Fin n), negMulLog (q T) :=
        Finset.sum_congr rfl fun T _ => by rw [if_neg (by simp [e])]; rfl
      rw [htr, hfa, zero_add]
    have hdrop_succ : ∀ j : Fin n,
        (∑ S : Finset (Fin (n + 1)), negMulLog (p S)) - (∑ S : Finset (Fin (n + 1)), if j.succ ∈ S then 0 else negMulLog (p S + p (insert j.succ S))) ≤
        (∑ T : Finset (Fin n), negMulLog (q T)) -
          (∑ T : Finset (Fin n), if j ∈ T then 0 else negMulLog (q T + q (insert j T))) := fun j => by
      let Snot := {T : Finset (Fin n) // j ∉ T}
      let ej : (Bool × Snot) ≃ Finset (Fin n) :=
        { toFun := fun ⟨b, T⟩ => if b then insert j T.1 else T.1
          invFun := fun T => (j ∈ T, ⟨T.erase j, Finset.notMem_erase j T⟩)
          left_inv := fun ⟨b, ⟨T, hT⟩⟩ => by ext <;> cases b <;> simp [hT, Finset.erase_insert hT]
          right_inv := fun T => by by_cases hj : j ∈ T <;> simp [hj] }
      let P : Bool × Snot × Bool → ℝ := fun ⟨b0, T, bj⟩ => p (e (b0, ej (bj, T)))
      have hP1 : ∑ t : Bool × Snot × Bool, P t = 1 := by
        rw [← hp1, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
      have hcd := cond_ent_drop (α := Bool) (β := Snot) (γ := Bool)
        (fun t => P (t.2.2, t.2.1, t.1)) (fun _ => hp0 _) (by
          rw [← hP1, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
          have h1 : ∀ T : Snot, ∑ bj : Bool, ∑ b0 : Bool, P (b0, T, bj) = ∑ b0 : Bool, ∑ bj : Bool, P (b0, T, bj) := fun _ => Finset.sum_comm
          simp_rw [h1]; exact Finset.sum_comm)
      have hHp : ∑ t : Bool × Snot × Bool, negMulLog (P (t.2.2, t.2.1, t.1)) = ∑ S, negMulLog (p S) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
        have h1 : ∀ T : Snot, ∑ bj : Bool, ∑ b0 : Bool, negMulLog (P (b0, T, bj)) = ∑ b0 : Bool, ∑ bj : Bool, negMulLog (P (b0, T, bj)) := fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b0 _ => by rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Finset.sum_comm]
      have hHp_drop : ∑ yz : Snot × Bool, negMulLog (∑ bj : Bool, P (yz.2, yz.1, bj)) = ∑ S, if j.succ ∈ S then 0 else negMulLog (p S + p (insert j.succ S)) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_bool]
        have htr : ∑ T : Snot, (if j.succ ∈ e (b0, ej (true, T)) then 0 else
            negMulLog (p (e (b0, ej (true, T))) + p (insert j.succ (e (b0, ej (true, T)))))) = 0 :=
          Finset.sum_eq_zero fun T _ => by rw [if_pos (by cases b0 <;> simp [e, ej])]
        rw [htr, zero_add]; refine Finset.sum_congr rfl fun T _ => ?_
        rw [if_neg (by cases b0 <;> simp [e, ej, T.2]), Fintype.sum_bool]; dsimp [P]
        have hins : insert j.succ (e (b0, ej (false, T))) = e (b0, ej (true, T)) := by
          cases b0 <;> ext k <;> refine Fin.cases ?_ ?_ k <;> simp [e, ej]
        rw [hins, add_comm]
      have hHq : ∑ xy : Bool × Snot, negMulLog (∑ b0 : Bool, P (b0, xy.2, xy.1)) = ∑ T, negMulLog (q T) := by
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun bj _ => Finset.sum_congr rfl fun T _ => by rw [Fintype.sum_bool]; dsimp [P, q]; rw [add_comm]
      have hHq_drop : ∑ T : Snot, negMulLog (∑ bj : Bool, ∑ b0 : Bool, P (b0, T, bj)) = ∑ T, if j ∈ T then 0 else negMulLog (q T + q (insert j T)) := by
        rw [← Equiv.sum_comp ej, Fintype.sum_prod_type, Fintype.sum_bool]
        have htr : ∑ T : Snot, (if j ∈ ej (true, T) then 0 else negMulLog (q (ej (true, T)) + q (insert j (ej (true, T))))) = 0 :=
          Finset.sum_eq_zero fun T _ => by simp [ej]
        rw [htr, zero_add]; refine Finset.sum_congr rfl fun T _ => ?_
        rw [Fintype.sum_bool]; simp_rw [Fintype.sum_bool]; dsimp [P, q, ej]; rw [if_neg T.2]; congr 1; ring
      dsimp only at hcd; rw [hHp, hHp_drop, hHq, hHq_drop] at hcd; exact hcd
    rw [Fin.sum_univ_succ, hdrop0]; have hsum_succ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdrop_succ j
    linarith [ih q hq0 hq1]
private noncomputable def pivInd {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (x : Fin n → Bool) : ℝ := if f x ≠ f (fl x i) then 1 else 0
private noncomputable def Iji {n : ℕ} (f : (Fin n → Bool) → Bool) (i j : Fin n) : ℝ := avg fun x => ((pivInd f i x - pivInd f i (fl x j)) / 2) ^ 2
private noncomputable def Epiv {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ := ∑ i, ∑ j, Iji f i j
private def restr {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (z x : Fin n → Bool) : Bool := f fun i => if i ∈ S then x i else z i
private noncomputable def restrF {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) : ℝ := avg fun z => entF fun x => sgn (restr f S z x)
private noncomputable def restrHp {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) : ℝ := ∑ S : Finset (Fin n), p ^ S.card * (1 - p) ^ (n - S.card) * restrF f S
private lemma pivInd_eq_sq {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (x : Fin n → Bool) : pivInd f i x = (sgn (f x) - sgn (f (fl x i))) ^ 2 / 4 := by
  unfold pivInd; cases f x <;> cases f (fl x i) <;> norm_num [sgn]
private lemma Iji_self {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Iji f i i = 0 := by
  unfold Iji
  have h0 : ∀ x, ((pivInd f i x - pivInd f i (fl x i)) / 2) ^ 2 = 0 := fun x => by unfold pivInd; rw [fl_fl]; by_cases h : f x = f (fl x i) <;> simp [h, eq_comm]
  simp [avg, h0]
private lemma restr_update_mem {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (z x : Fin n → Bool) {i : Fin n} (hi : i ∈ S) (b : Bool) :
    restr f S z (update x i b) = restr f (S.erase i) (update z i b) x := by
  unfold restr; congr 1; ext j; by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]
private lemma avg_restr_sum_pair {n : ℕ} (S : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) : avg (fun z => avg fun x => g fun i => if i ∈ S then x i else z i) = avg g := by
  let sw (z x : Fin n → Bool) : (Fin n → Bool) × (Fin n → Bool) := (fun i => if i ∈ S then x i else z i, fun i => if i ∈ S then z i else x i)
  have hsw_inv : Function.Involutive (fun p : (Fin n → Bool) × (Fin n → Bool) => sw p.1 p.2) := fun ⟨z, x⟩ => by
    ext i <;> by_cases hi : i ∈ S <;> simp [sw, hi]
  unfold avg; rw [← Finset.mul_sum]
  have hprod : (∑ z : Fin n → Bool, ∑ x : Fin n → Bool, g fun i => if i ∈ S then x i else z i) = ∑ p : (Fin n → Bool) × (Fin n → Bool), g (sw p.1 p.2).1 :=
    (Fintype.sum_prod_type (fun p : (Fin n → Bool) × (Fin n → Bool) => g (sw p.1 p.2).1)).symm
  have hcomp : (∑ p : (Fin n → Bool) × (Fin n → Bool), g (sw p.1 p.2).1) = ∑ p : (Fin n → Bool) × (Fin n → Bool), g p.1 :=
    Equiv.sum_comp hsw_inv.toPerm (fun p => g p.1)
  rw [hprod, hcomp, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp
private lemma avg_restr_di_sq {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) (i : Fin n) :
    avg (fun z => avg fun x => di (fun y => sgn (restr f S z y)) i x ^ 2) =
      if i ∈ S then avg fun x => di (fun y => sgn (f y)) i x ^ 2 else 0 := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hpt : ∀ z x, di (fun y => sgn (restr f S z y)) i x ^ 2 = di (fun y => sgn (f y)) i (fun k => if k ∈ S then x k else z k) ^ 2 := fun z x => by
      rw [di_sq_eq_fl, di_sq_eq_fl]; unfold restr fl
      have hfl : (fun k => if k ∈ S then update x i (!(x i)) k else z k) = update (fun k => if k ∈ S then x k else z k) i (!(if i ∈ S then x i else z i)) := by
        ext k; by_cases hki : k = i
        · subst hki; simp [hi]
        · simp [hki]
      rw [hfl]
    simp_rw [hpt]; exact avg_restr_sum_pair S (fun w => di (fun y => sgn (f y)) i w ^ 2)
  · rw [if_neg hi]
    have h0 : ∀ z x, di (fun y => sgn (restr f S z y)) i x = 0 := fun z x => by
      unfold di restr; dsimp only
      have heq : (fun k => if k ∈ S then update x i false k else z k) = fun k => if k ∈ S then update x i true k else z k := by
        ext k; by_cases hk : k ∈ S
        · simp [hk, ne_of_mem_of_not_mem hk hi]
        · simp [hk]
      rw [heq]; ring
    simp [h0, avg]
private lemma avg_restr_epiv_coord {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    {i : Fin n} (hi : i ∈ S) :
    avg (fun z => dirE (pivInd (restr f S z) i)) = ∑ j ∈ S.erase i, Iji f i j := by
  unfold dirE; rw [avg_sum]
  have hj : ∀ j : Fin n, avg (fun z => avg fun x => di (pivInd (restr f S z) i) j x ^ 2) = if j ∈ S.erase i then Iji f i j else 0 := fun j => by
    by_cases hji : j = i
    · subst hji; rw [if_neg (Finset.notMem_erase _ _)]
      have h0 : ∀ z x, di (pivInd (restr f S z) j) j x ^ 2 = 0 := fun z x => by
        rw [di_sq_eq_fl]; unfold pivInd; rw [fl_fl]; by_cases h : restr f S z x ≠ restr f S z (fl x j)
        · rw [if_pos h, if_pos h.symm]; ring
        · push Not at h; rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]; ring
      simp [h0, avg]
    · by_cases hjS : j ∈ S
      · rw [if_pos (Finset.mem_erase.mpr ⟨hji, hjS⟩)]
        have hpt : ∀ z x, di (pivInd (restr f S z) i) j x ^ 2 =
            ((pivInd f i (fun k => if k ∈ S then x k else z k) -
              pivInd f i (fl (fun k => if k ∈ S then x k else z k) j)) / 2) ^ 2 := fun z x => by
          rw [di_sq_eq_fl]; unfold pivInd restr fl
          have hfl : ∀ (u : Fin n → Bool) (r : Fin n), r ∈ S → (fun k => if k ∈ S then update u r (!(u r)) k else z k) =
              update (fun k => if k ∈ S then u k else z k) r (!(if r ∈ S then u r else z r)) := fun u r hr => by
            ext k; by_cases hkr : k = r
            · subst hkr; simp [hr]
            · simp [hkr]
          rw [hfl x i hi, hfl x j hjS, hfl (update x j (!(x j))) i hi, hfl x j hjS]; simp only [hi, hjS, ite_true, Function.update_of_ne (Ne.symm hji)]
        simp_rw [hpt]; exact avg_restr_sum_pair S (fun w => ((pivInd f i w - pivInd f i (fl w j)) / 2) ^ 2)
      · rw [if_neg (fun hm => hjS (Finset.mem_of_mem_erase hm))]
        have h0 : ∀ z x, di (pivInd (restr f S z) i) j x = 0 := fun z x => by
          unfold di pivInd restr fl
          have heq : ∀ b : Bool, (fun k => if k ∈ S then update x j b k else z k) = fun k => if k ∈ S then x k else z k := fun b => by
            ext k; by_cases hk : k ∈ S
            · simp [hk, ne_of_mem_of_not_mem hk hjS]
            · simp [hk]
          have heq2 : ∀ b : Bool, (fun k => if k ∈ S then update (update x j b) i (!(update x j b i)) k else z k) =
              fun k => if k ∈ S then update x i (!(x i)) k else z k := fun b => by
            ext k; by_cases hk : k ∈ S
            · by_cases hki : k = i
              · subst hki; simp [hk, Ne.symm hji]
              · simp [hk, hki, ne_of_mem_of_not_mem hk hjS]
            · simp [hk]
          rw [heq false, heq true, heq2 false, heq2 true]; ring
        simp [h0, avg]
  simp_rw [hj, Finset.sum_ite_mem, Finset.univ_inter]
private lemma sum_binom_compl {n : ℕ} (p : ℝ) (A : Finset (Fin n)) : ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) = 1 := by
  have h1 : ∀ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) = ∏ i ∈ A, if i ∈ S then p else 1 - p := fun S hS => by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]; have hsub : S ⊆ A := Finset.mem_powerset.mp hS
    have h1' : A.filter (· ∈ S) = S := by ext i; simp; exact fun hi => hsub hi
    have h2' : (A.filter (· ∉ S)).card = A.card - S.card := by rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub]
    rw [h1', h2']
  rw [Finset.sum_congr rfl h1, sum_powerset_prod_ite]; simp
private lemma hasDerivAt_bern_poly {n : ℕ} (F : Finset (Fin n) → ℝ) (p : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ S : Finset (Fin n), t ^ S.card * (1 - t) ^ (n - S.card) * F S)
      (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) p := by
  have hterm : ∀ S : Finset (Fin n),
      HasDerivAt (fun t : ℝ => t ^ S.card * (1 - t) ^ (n - S.card) * F S)
        (((S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (n - S.card) -
          ((n - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (n - S.card - 1)) * F S) p := fun S => by
    have hd1 : HasDerivAt (fun t : ℝ => t ^ S.card) ((S.card : ℝ) * p ^ (S.card - 1)) p := hasDerivAt_pow S.card p
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (n - S.card))
        (((n - S.card : ℕ) : ℝ) * (1 - p) ^ (n - S.card - 1) * (-1)) p :=
      (((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)).congr_deriv (by norm_num)).fun_pow (n - S.card)
    exact ((hd1.fun_mul hd2).mul_const (F S)).congr_deriv (by ring)
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun S _ => hterm S).congr_deriv ?_
  have hpos_part : ∑ S : Finset (Fin n), (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (n - S.card) * F S =
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F (insert i S) := by
    have h1 : ∀ S : Finset (Fin n), (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (n - S.card) * F S =
        ∑ i : Fin n, if i ∈ S then p ^ (S.card - 1) * (1 - p) ^ (n - S.card) * F S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; have hc : (Finset.univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by congr 1; ext i; simp
      rw [hc]; ring
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
    refine Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by simp) ?_ ?_ ?_
    · intro S₁ h1 S₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simpa [Finset.insert_erase h1, Finset.insert_erase h2] using congrArg (insert i) heq
    · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT; exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hS⟩
      have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hS; have hsub : n - 1 - (S.card - 1) = n - S.card := by omega
      rw [hcard, hsub, Finset.insert_erase hS]
  have hneg_part : ∑ S : Finset (Fin n), ((n - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (n - S.card - 1) * F S =
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F S := by
    have h1 : ∀ S : Finset (Fin n), ((n - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (n - S.card - 1) * F S =
        ∑ i : Fin n, if i ∉ S then p ^ S.card * (1 - p) ^ (n - 1 - S.card) * F S else 0 := fun S => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
        rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp
      have hsub : n - 1 - S.card = n - S.card - 1 := by omega
      rw [hc, hsub]; ring
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]; rw [hpos_part, hneg_part]
private lemma restrF_empty {n : ℕ} (f : (Fin n → Bool) → Bool) : restrF f ∅ = 0 := by
  unfold restrF
  have hpt : ∀ z, entF (fun x => sgn (restr f ∅ z x)) = 0 := fun z => by
    unfold entF; refine Finset.sum_eq_zero fun S _ => ?_
    have hfh : fh (fun x => sgn (restr f ∅ z x)) S = if S = ∅ then sgn (f z) else 0 := by
      unfold fh restr
      have hc : (fun x => sgn (f fun i => if i ∈ (∅ : Finset (Fin n)) then x i else z i) * chi S x) = fun x => sgn (f z) * chi S x := funext fun x => by simp
      rw [hc, avg_const_mul, avg_chi]; split_ifs <;> ring
    rw [hfh]; split_ifs with hS
    · rw [sgn_sq]; simp
    · simp
  simp [hpt, avg]
private lemma restrHp_zero {n : ℕ} (f : (Fin n → Bool) → Bool) : restrHp f 0 = 0 := by
  unfold restrHp; rw [Finset.sum_eq_single ∅]
  · simp [restrF_empty]
  · intro S _ hne; have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); rw [zero_pow hpos.ne', zero_mul, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
private lemma restrHp_one {n : ℕ} (f : (Fin n → Bool) → Bool) : restrHp f 1 = entF (sgn ∘ f) := by
  unfold restrHp; rw [Finset.sum_eq_single Finset.univ]
  · simp only [one_pow, one_mul, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]; unfold restrF
    have hpt : ∀ z, entF (fun x => sgn (restr f Finset.univ z x)) = entF (sgn ∘ f) := fun z => by congr 1; ext x; simp [restr]
    simp_rw [hpt]; exact avg_const _
  · intro S _ hne; have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    have hlt : S.card < n := by
      have : S.card ≠ n := fun heq => hne (Finset.eq_univ_of_card S (by simpa using heq)); omega
    have hpos : 0 < n - S.card := by omega
    rw [sub_self, zero_pow hpos.ne', mul_zero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
private lemma restrF_diff {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    restrF f (insert i S) - restrF f S =
      avg fun z => entF (fun x => sgn (restr f (insert i S) z x)) -
        (entF (fun x => sgn (restr f (insert i S) z (update x i false))) +
         entF (fun x => sgn (restr f (insert i S) z (update x i true)))) / 2 := by
  have h01 : avg (fun z => (entF (fun x => sgn (restr f (insert i S) z (update x i false))) + entF (fun x => sgn (restr f (insert i S) z (update x i true)))) / 2) =
      avg fun z => entF (fun x => sgn (restr f S z x)) := by
    have hrew : ∀ (b : Bool) (z : Fin n → Bool), entF (fun x => sgn (restr f (insert i S) z (update x i b))) =
        entF (fun x => sgn (restr f S (update z i b) x)) := fun b z => by
      congr 1; ext x; rw [restr_update_mem f (insert i S) z x (Finset.mem_insert_self i S) b, Finset.erase_insert hi]
    simp_rw [hrew]
    have hpair : ∀ z, (entF (fun x => sgn (restr f S (update z i false) x)) + entF (fun x => sgn (restr f S (update z i true) x))) / 2 =
        (entF (fun x => sgn (restr f S z x)) + entF (fun x => sgn (restr f S (fl z i) x))) / 2 := fun z => by
      unfold fl; cases hzi : z i
      · have hf : update z i false = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
        simp [hf]
      · have ht : update z i true = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
        simp [ht]; ring
    simp_rw [hpair]
    have hsp : avg (fun z => (entF (fun x => sgn (restr f S z x)) + entF (fun x => sgn (restr f S (fl z i) x))) / 2) =
        (1 / 2 : ℝ) * (avg (fun z => entF (fun x => sgn (restr f S z x))) +
          avg (fun z => entF (fun x => sgn (restr f S (fl z i) x)))) := by
      rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
    rw [hsp, avg_flip i (fun z => entF (fun x => sgn (restr f S z x)))]; ring
  unfold restrF; rw [← h01, ← avg_sub]
private lemma pointwise_rf1_rf2 {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    let s := sgn ∘ f; let M := ∑ T : Finset (Fin n) with i ∉ T, negMulLog (fh s T ^ 2 + fh s (insert i T) ^ 2)
    let Hc := entF s - M; let Ei := M - (entF (fun x => s (update x i false)) + entF (fun x => s (update x i true))) / 2
    Hc - Ei ≤ ufn (infC s i) ∧ ufn (infC s i) ≤ 2 * log 2 * dirE (pivInd f i) ∧
    Hc + Ei ≤ vfn (infC s i) ∧ vfn (infC s i) ≤ 8 * log 2 * dirE (pivInd f i) := by
  intro s M Hc Ei; have hh1 : avg (fun x => s x ^ 2) = 1 := by simp [s, sgn_sq, avg_const]
  have hsc := single_coord_exact s hh1 i
  have hIi_eq : infC s i = avg fun x => if decide (f x ≠ f (fl x i)) then (1 : ℝ) else 0 := by
    rw [← avg_di_sq_eq_infC]; refine congrArg avg (funext fun x => ?_)
    rw [di_sq_eq_fl]; dsimp [s]; cases f x <;> cases f (fl x i) <;> norm_num [sgn]
  have hIi0 : 0 ≤ infC s i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hIi1 : infC s i ≤ 1 := by rw [← hh1, ← parseval s]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  set m := min (infC s i) (1 - infC s i); have hm0 : 0 ≤ m := le_min hIi0 (by linarith)
  have hm12 : m ≤ 1 / 2 := by
    dsimp [m]; rcases le_total (infC s i) (1 - infC s i) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hu_eq : ufn (infC s i) = ufn m := by
    dsimp [m]; rcases le_total (infC s i) (1 - infC s i) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; unfold ufn h2; ring_nf
  have hv_eq : vfn (infC s i) = vfn m := by
    dsimp [m]; rcases le_total (infC s i) (1 - infC s i) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; unfold vfn h2 gphi; congr 1 <;> [ring_nf; (congr 2; ring)]
  have hharper := harper_min (fun x => decide (f x ≠ f (fl x i)))
  have hpiv_eq : (fun x => if decide (f x ≠ f (fl x i)) then (1 : ℝ) else 0) = pivInd f i := funext fun x => by unfold pivInd; simp
  rw [← hIi_eq, hpiv_eq] at hharper; refine ⟨hsc.1, ?_, hsc.2.1, ?_⟩
  · rw [hu_eq]; exact (ufn_le_negMulLog hm0 hm12).trans hharper
  · rw [hv_eq]; exact (vfn_le_four_negMulLog hm0 hm12).trans (by linarith)
private lemma restrHp_upper_rf2 {n : ℕ} (f : (Fin n → Bool) → Bool) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : restrHp f p ≤ 4 * log 2 * p ^ 2 * Epiv f := by
  set F := restrF f; set Hp := restrHp f; set E := Epiv f
  have hdiff : ∀ (i : Fin n) (S : Finset (Fin n)), i ∉ S → F (insert i S) - F S ≤ 8 * log 2 * ∑ j ∈ S, Iji f i j := fun i S hi => by
    dsimp [F]; rw [restrF_diff f i S hi]
    have hpt : ∀ z, entF (fun x => sgn (restr f (insert i S) z x)) -
        (entF (fun x => sgn (restr f (insert i S) z (update x i false))) + entF (fun x => sgn (restr f (insert i S) z (update x i true)))) / 2 ≤
        8 * log 2 * dirE (pivInd (restr f (insert i S) z) i) := fun z => by
      have hpw := pointwise_rf1_rf2 (restr f (insert i S) z) i; have h1 := hpw.2.2.1; have h2 := hpw.2.2.2
      change entF (sgn ∘ restr f (insert i S) z) -
          (entF (fun x => (sgn ∘ restr f (insert i S) z) (update x i false)) + entF (fun x => (sgn ∘ restr f (insert i S) z) (update x i true))) / 2 ≤ _
      linarith
    calc avg _ ≤ avg (fun z => 8 * log 2 * dirE (pivInd (restr f (insert i S) z) i)) := avg_mono hpt
      _ = 8 * log 2 * avg (fun z => dirE (pivInd (restr f (insert i S) z) i)) := avg_const_mul _ _
      _ = 8 * log 2 * ∑ j ∈ S, Iji f i j := by rw [avg_restr_epiv_coord f (insert i S) (Finset.mem_insert_self i S), Finset.erase_insert hi]
  have hHp_deriv_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (F (insert i S) - F S)) ≤ 8 * log 2 * u * E := fun u hu => by
    have hu0 : 0 ≤ u := hu.1; have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
    have hE_eq : E = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Iji f i j := by
      dsimp [E]; unfold Epiv; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Iji_self, zero_add]
    have h1 : (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (F (insert i S) - F S)) ≤
        ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (8 * log 2 * ∑ j ∈ S, Iji f i j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun S hS =>
        mul_le_mul_of_nonneg_left (hdiff i S (Finset.mem_filter.mp hS).2) (by positivity)
    have h2 : ∀ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (8 * log 2 * ∑ j ∈ S, Iji f i j) =
        8 * log 2 * u * ∑ j ∈ Finset.univ.erase i, Iji f i j := fun i => by
      have hcard_er : (Finset.univ.erase i).card = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
      have hrew : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (8 * log 2 * ∑ j ∈ S, Iji f i j) =
          ∑ j ∈ Finset.univ.erase i, if j ∈ S then
            8 * log 2 * (u ^ S.card * (1 - u) ^ (n - 1 - S.card)) * Iji f i j else 0 := fun S hS => by
        have hiS := (Finset.mem_filter.mp hS).2; rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        have hsub : (Finset.univ.erase i).filter (· ∈ S) = S := by ext j; simp; exact fun hj => ne_of_mem_of_not_mem hj hiS
        rw [hsub]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1; rw [← Finset.sum_filter]
      let A := (Finset.univ.erase i).erase j; have hAcard : A.card = n - 2 := by dsimp [A]; rw [Finset.card_erase_of_mem hj, hcard_er]; omega
      have hbij : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)).filter (fun S => j ∈ S),
            8 * log 2 * (u ^ S.card * (1 - u) ^ (n - 1 - S.card)) * Iji f i j =
          ∑ T ∈ A.powerset, 8 * log 2 * u * Iji f i j * (u ^ T.card * (1 - u) ^ (A.card - T.card)) := by
        refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; rw [Finset.mem_powerset]; intro k hk; have hk' := Finset.mem_erase.mp hk
          exact Finset.mem_erase.mpr ⟨hk'.1, Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hk'.2 hS.1, Finset.mem_univ k⟩⟩
        · intro S₁ h1 S₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          simpa [Finset.insert_erase h1.2, Finset.insert_erase h2.2] using congrArg (insert j) heq
        · intro T hT; have hTsub := Finset.mem_powerset.mp hT; have hiT : i ∉ T := fun h => by have := hTsub h; simp [A] at this
          have hjT : j ∉ T := fun h => by have := hTsub h; simp [A] at this
          refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, true_or, and_true]; rintro (rfl | h')
          · exact hji rfl
          · exact hiT h'
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hS.2⟩
          have hsc : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hS.2
          have hn2 : n ≥ 2 := by
            have hcl := Finset.card_le_univ ({i, j} : Finset (Fin n)); rw [Finset.card_pair hji.symm, Fintype.card_fin] at hcl; exact hcl
          have hsub : A.card - (S.erase j).card = n - 1 - S.card := by rw [hAcard, hsc]; omega
          rw [hsub, hsc, show u ^ S.card = u * u ^ (S.card - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]; ring]; ring
      rw [hbij, ← Finset.mul_sum, sum_binom_compl u A, mul_one]
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, ← hE_eq] at h1; exact h1
  let G : ℝ → ℝ := fun u => 4 * log 2 * u ^ 2 * E - Hp u
  have hdG : ∀ u : ℝ, HasDerivAt G
      (8 * log 2 * u * E - ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (F (insert i S) - F S)) u := fun u => by
    have hd1 : HasDerivAt (fun x : ℝ => 4 * log 2 * x ^ 2 * E) (8 * log 2 * u * E) u :=
      (((hasDerivAt_pow 2 u).const_mul (4 * log 2)).mul_const E).congr_deriv (by push_cast; ring)
    exact hd1.fun_sub (hasDerivAt_bern_poly F u)
  have hmono : MonotoneOn G (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun u _ => (hdG u).continuousAt.continuousWithinAt)
      (fun u _ => (hdG u).differentiableAt.differentiableWithinAt)
      fun u hu => by rw [(hdG u).deriv]; linarith [hHp_deriv_le u (interior_subset hu)]
  have h0 : G 0 = 0 := by dsimp [G, Hp]; rw [restrHp_zero]; ring
  have hge := hmono ⟨le_rfl, zero_le_one⟩ hp hp.1; dsimp [G] at hge; linarith
private lemma restrHp_ode {n : ℕ} (f : (Fin n → Bool) → Bool)
    (ht : 0 < ∑ i : Fin n, infC (sgn ∘ f) i) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    let t := ∑ i : Fin n, infC (sgn ∘ f) i
    entF (sgn ∘ f) / t - restrHp f p₀ / (p₀ * t) ≤ 2 * log (1 / p₀) := by
  intro t; set s := sgn ∘ f; set F := restrF f; set Hp := restrHp f
  have hS_han : ∀ S : Finset (Fin n), (∑ i ∈ S, (F S - F (S.erase i))) - F S ≤ 2 * ∑ i ∈ S, avg fun x => di s i x ^ 2 := fun S => by
    have hpeel_S : ∀ z : Fin n → Bool,
        (∑ i ∈ S, (entF (fun x => sgn (restr f S z x)) -
          (entF (fun x => sgn (restr f S z (update x i false))) + entF (fun x => sgn (restr f S z (update x i true)))) / 2)) -
        entF (fun x => sgn (restr f S z x)) ≤
        2 * ∑ i ∈ S, avg fun x => di (fun y => sgn (restr f S z y)) i x ^ 2 := fun z => by
      let h : (Fin n → Bool) → ℝ := fun x => sgn (restr f S z x)
      have hh1 : avg (fun x => h x ^ 2) = 1 := by simp [h, sgn_sq, avg_const]
      have h1 : ∀ i ∈ S, entF h - (entF (fun x => h (update x i false)) + entF (fun x => h (update x i true))) / 2 ≤
          (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) +
          2 * avg fun x => di h i x ^ 2 := fun i _ => by
        have hsc := single_coord_exact h hh1 i
        have hM_eq : (∑ T : Finset (Fin n) with i ∉ T, negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) =
            ∑ T : Finset (Fin n), if i ∈ T then 0 else negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun T _ => by by_cases hi : i ∈ T <;> simp [hi]
        rw [← hM_eq, avg_di_sq_eq_infC]; dsimp only at hsc; linarith [hsc.2.2]
      have hsum1 := Finset.sum_le_sum h1; rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
      have hhan := han_ineq_finset n (fun T => fh h T ^ 2) (fun _ => sq_nonneg _) (by rw [parseval h]; exact hh1)
      have hsub_le : (∑ i ∈ S, (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2))) ≤
          ∑ i : Fin n, (entF h - ∑ T : Finset (Fin n), if i ∈ T then 0 else negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ => ?_
        have hent_sp : entF h = ∑ T : Finset (Fin n), if i ∈ T then 0 else
            negMulLog (fh h T ^ 2) + negMulLog (fh h (insert i T) ^ 2) := by
          unfold entF
          have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∉ T)
            (fun T => negMulLog (fh h T ^ 2))).symm
          simp only [not_not] at hsp; rw [hsp, sum_filter_insert i (fun T => negMulLog (fh h T ^ 2)), ← Finset.sum_add_distrib, Finset.sum_filter]
          exact Finset.sum_congr rfl fun T _ => by by_cases hi : i ∈ T <;> simp [hi]
        have hdrop_le : ∑ T : Finset (Fin n), (if i ∈ T then 0 else negMulLog (fh h T ^ 2 + fh h (insert i T) ^ 2)) ≤ entF h := by
          rw [hent_sp]; refine Finset.sum_le_sum fun T _ => ?_
          by_cases hi : i ∈ T
          · simp [hi]
          · simp only [if_neg hi]; exact negMulLog_add_le (sq_nonneg _) (sq_nonneg _)
        linarith
      dsimp only [h] at hsum1 hsub_le hhan; unfold entF at hsum1 hsub_le ⊢; linarith
    have hlhs_eq : (∑ i ∈ S, (F S - F (S.erase i))) - F S =
        avg fun z => (∑ i ∈ S, (entF (fun x => sgn (restr f S z x)) -
          (entF (fun x => sgn (restr f S z (update x i false))) +
           entF (fun x => sgn (restr f S z (update x i true)))) / 2)) - entF (fun x => sgn (restr f S z x)) := by
      rw [avg_sub, avg_sum]; congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := restrF_diff f i (S.erase i) (Finset.notMem_erase i S); rwa [Finset.insert_erase hi] at h1
    rw [hlhs_eq]
    calc avg _ ≤ avg (fun z => 2 * ∑ i ∈ S, avg fun x => di (fun y => sgn (restr f S z y)) i x ^ 2) := avg_mono hpeel_S
      _ = 2 * ∑ i ∈ S, avg fun z => avg fun x => di (fun y => sgn (restr f S z y)) i x ^ 2 := by rw [avg_const_mul, avg_sum]
      _ = 2 * ∑ i ∈ S, avg fun x => di s i x ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun i hi => ?_
          dsimp [s]; change avg (fun z => avg fun x => di (fun y => sgn (restr f S z y)) i x ^ 2) = avg fun x => di (fun y => sgn (f y)) i x ^ 2
          rw [avg_restr_di_sq f S i, if_pos hi]
  have hode_diff : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      p * (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) - Hp p ≤ 2 * p * t := fun p hp => by
    have hp0 : 0 ≤ p := hp.1; have hp1 : 0 ≤ 1 - p := by linarith [hp.2]
    have hreidx : p * (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S)) =
        ∑ C : Finset (Fin n), p ^ C.card * (1 - p) ^ (n - C.card) * ∑ i ∈ C, (F C - F (C.erase i)) := by
      rw [Finset.mul_sum]
      have h1 : ∀ i : Fin n, p * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), p ^ S.card * (1 - p) ^ (n - 1 - S.card) * (F (insert i S) - F S) =
          ∑ C : Finset (Fin n), if i ∈ C then p ^ C.card * (1 - p) ^ (n - C.card) * (F C - F (C.erase i)) else 0 := fun i => by
        rw [Finset.mul_sum, ← Finset.sum_filter (p := fun C : Finset (Fin n) => i ∈ C) (s := Finset.univ)]
        refine Finset.sum_bij (fun S _ => insert i S) (fun _ _ => by simp) ?_ ?_ ?_
        · intro S₁ h1 S₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun C => C.erase i) heq
        · intro C hC; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC; exact ⟨C.erase i, by simp, Finset.insert_erase hC⟩
        · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS; rw [Finset.erase_insert hS, Finset.card_insert_of_notMem hS, pow_succ]
          have hsub : n - 1 - S.card = n - (S.card + 1) := by omega
          rw [hsub]; ring
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun C _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]; have hc : Finset.univ.filter (fun i : Fin n => i ∈ C) = C := by ext i; simp
      rw [hc]
    rw [hreidx]; dsimp [Hp]; unfold restrHp; rw [← Finset.sum_sub_distrib]
    have hle : ∑ C : Finset (Fin n), (p ^ C.card * (1 - p) ^ (n - C.card) * (∑ i ∈ C, (F C - F (C.erase i))) - p ^ C.card * (1 - p) ^ (n - C.card) * F C) ≤
        ∑ C : Finset (Fin n), p ^ C.card * (1 - p) ^ (n - C.card) * (2 * ∑ i ∈ C, avg fun x => di s i x ^ 2) :=
      Finset.sum_le_sum fun C _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (hS_han C) (by positivity)
    have hrhs : ∑ C : Finset (Fin n), p ^ C.card * (1 - p) ^ (n - C.card) * (2 * ∑ i ∈ C, avg fun x => di s i x ^ 2) = 2 * p * t := by
      have ht_eq : t = ∑ i : Fin n, avg fun x => di s i x ^ 2 := (dirE_eq_sum_infC s).symm
      rw [ht_eq, Finset.mul_sum]
      have hrew : ∀ C : Finset (Fin n), p ^ C.card * (1 - p) ^ (n - C.card) * (2 * ∑ i ∈ C, avg fun x => di s i x ^ 2) =
          ∑ i : Fin n, if i ∈ C then 2 * avg (fun x => di s i x ^ 2) * (p ^ C.card * (1 - p) ^ (n - C.card)) else 0 := fun C => by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]; have hc : Finset.univ.filter (fun i : Fin n => i ∈ C) = C := by ext i; simp
        rw [hc]; exact Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hrew]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]; have hcard_er : (Finset.univ.erase i).card = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
      have hbij : ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin n) => i ∈ C), 2 * avg (fun x => di s i x ^ 2) * (p ^ C.card * (1 - p) ^ (n - C.card)) =
          ∑ T ∈ (Finset.univ.erase i).powerset,
            2 * p * avg (fun x => di s i x ^ 2) * (p ^ T.card * (1 - p) ^ ((Finset.univ.erase i).card - T.card)) := by
        refine Finset.sum_bij (fun C _ => C.erase i) ?_ ?_ ?_ ?_
        · intro C _; rw [Finset.mem_powerset]; intro k hk; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, Finset.mem_univ k⟩
        · intro C₁ h1 C₂ h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          simpa [Finset.insert_erase h1, Finset.insert_erase h2] using congrArg (insert i) heq
        · intro T hT; have hiT : i ∉ T := fun h => by have := Finset.mem_powerset.mp hT h; simp at this
          exact ⟨insert i T, by simp, Finset.erase_insert hiT⟩
        · intro C hC; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC; have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨i, hC⟩
          have hsc : (C.erase i).card = C.card - 1 := Finset.card_erase_of_mem hC
          have hsub : (Finset.univ.erase i).card - (C.erase i).card = n - C.card := by rw [hcard_er, hsc]; omega
          rw [hsub, hsc, show p ^ C.card = p * p ^ (C.card - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]; ring]; ring
      rw [hbij, ← Finset.mul_sum, sum_binom_compl p (Finset.univ.erase i), mul_one]
    linarith
  let K : ℝ → ℝ := fun u => 2 * log u - Hp u / (u * t)
  have hdK : ∀ u ∈ Set.Icc p₀ 1, HasDerivAt K
      ((2 * u * t - (u * (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        u ^ S.card * (1 - u) ^ (n - 1 - S.card) * (F (insert i S) - F S)) - Hp u)) / (u ^ 2 * t)) u := fun u hu => by
    have hupos : 0 < u := lt_of_lt_of_le hp₀ hu.1
    have hd_log : HasDerivAt (fun x : ℝ => 2 * log x) (2 / u) u := ((hasDerivAt_log hupos.ne').const_mul 2).congr_deriv (by rw [div_eq_mul_inv])
    have hd_den : HasDerivAt (fun x : ℝ => x * t) t u := by simpa using (hasDerivAt_id' u).mul_const t
    have hd_quot := (hasDerivAt_bern_poly F u).fun_div hd_den (mul_pos hupos ht).ne'
    exact (hd_log.fun_sub hd_quot).congr_deriv (by
      have halg : ∀ A B : ℝ, 2 / u - (A * (u * t) - B * t) / (u * t) ^ 2 = (2 * u * t - (u * A - B)) / (u ^ 2 * t) := fun A B => by
        have hu0 := hupos.ne'; have ht0 := ht.ne'; have hut2 : (u * t) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hu0 ht0)
        have hu2t : u ^ 2 * t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu0) ht0; rw [div_sub_div _ _ hu0 hut2, div_eq_div_iff (mul_ne_zero hu0 hut2) hu2t]; ring
      dsimp [Hp, F]; unfold restrHp; exact halg _ _)
  have hmono : MonotoneOn K (Set.Icc p₀ 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc p₀ 1)
      (fun u hu => (hdK u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdK u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu => by
        have hu' := interior_subset hu; rw [(hdK u hu').deriv]; have hupos : 0 < u := lt_of_lt_of_le hp₀ hu'.1
        exact div_nonneg (by linarith [hode_diff u ⟨hupos.le, hu'.2⟩]) (mul_nonneg (sq_nonneg u) ht.le)
  have hle := hmono ⟨le_rfl, hp₁⟩ ⟨hp₁, le_rfl⟩ hp₁; dsimp [K, Hp] at hle; rw [log_one, mul_zero, zero_sub, one_mul, restrHp_one] at hle
  rw [one_div, log_inv]; linarith
private theorem thm1_rf2_global {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let t := ∑ i : Fin n, infC (sgn ∘ f) i; let E := Epiv f
    entF (sgn ∘ f) ≤ 4 * log 2 * E ∧
    (0 < t → t / (2 * log 2) ≤ E → entF (sgn ∘ f) ≤ (2 * log (E / t) + 2 + 2 * log (2 * log 2)) * t) := by
  intro t E; refine ⟨?_, ?_⟩
  · have h1 := restrHp_upper_rf2 f ⟨zero_le_one, le_rfl⟩; rw [restrHp_one, one_pow, mul_one] at h1; exact h1
  · intro ht hE; have hlog2 : 0 < log 2 := log_pos one_lt_two; have hEpos : 0 < E := lt_of_lt_of_le (div_pos ht (by positivity)) hE; set p₀ : ℝ := t / (2 * log 2 * E)
    have hp₀_pos : 0 < p₀ := div_pos ht (by positivity)
    have hp₀_le1 : p₀ ≤ 1 := (div_le_one (by positivity)).mpr (by
      have := (div_le_iff₀ (by positivity : 0 < 2 * log 2)).mp hE; linarith)
    have hode := restrHp_ode f ht hp₀_pos hp₀_le1; have hup := restrHp_upper_rf2 f ⟨hp₀_pos.le, hp₀_le1⟩
    have hkap : restrHp f p₀ / (p₀ * t) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hp₀_pos ht)]; have hsimp : 4 * log 2 * p₀ ^ 2 * E = 2 * (p₀ * t) := by dsimp [p₀]; field_simp [hlog2.ne', hEpos.ne']; ring
      linarith
    have hlog_eq : log (1 / p₀) = log (E / t) + log (2 * log 2) := by
      have hinv : 1 / p₀ = (E / t) * (2 * log 2) := by dsimp [p₀]; field_simp [ht.ne', hlog2.ne', hEpos.ne']
      rw [hinv, log_mul (div_pos hEpos ht).ne' (by positivity)]
    rw [hlog_eq] at hode; have hdiv : entF (sgn ∘ f) / t ≤ 2 * log (E / t) + 2 + 2 * log (2 * log 2) := by linarith
    exact (div_le_iff₀ ht).mp hdiv

/-! ### Part 3: Theorem 2 (`RF-3` & `RF-4` — Adaptive Decision-Tree Peeling & Randomized Query FEI) -/
private inductive DTree (n : ℕ)
  | leaf (b : Bool)
  | branch (i : Fin n) (t0 t1 : DTree n)
private def DTree.eval {n : ℕ} : DTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .branch i t0 t1, x => if x i then t1.eval x else t0.eval x
private noncomputable def DTree.avgDepth {n : ℕ} : DTree n → ℝ
  | .leaf _ => 0
  | .branch _ t0 t1 => 1 + (t0.avgDepth + t1.avgDepth) / 2
private noncomputable def Vpersp (D I : ℝ) : ℝ := if D = 0 then 0 else D * vfn (I / D)
private lemma Vpersp_concave_sum {ι : Type*} (s : Finset ι) (w D I : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hI : ∀ k ∈ s, 0 ≤ I k) (hID : ∀ k ∈ s, I k ≤ D k) :
    ∑ k ∈ s, w k * Vpersp (D k) (I k) ≤ Vpersp (∑ k ∈ s, w k * D k) (∑ k ∈ s, w k * I k) := by
  set Ds := ∑ k ∈ s, w k * D k; set Is := ∑ k ∈ s, w k * I k; have hD : ∀ k ∈ s, 0 ≤ D k := fun k hk => le_trans (hI k hk) (hID k hk)
  have hDs : 0 ≤ Ds := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hD k hk)
  by_cases hDs0 : Ds = 0
  · have hzero : ∀ k ∈ s, w k * Vpersp (D k) (I k) = 0 := fun k hk => by
      have hterm0 : w k * D k = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (hD j hj)).mp hDs0 k hk
      rcases mul_eq_zero.mp hterm0 with hwk | hDk
      · rw [hwk, zero_mul]
      · unfold Vpersp; rw [if_pos hDk, mul_zero]
    rw [Finset.sum_eq_zero hzero]; unfold Vpersp; rw [if_pos hDs0]
  · have hDs_pos : 0 < Ds := lt_of_le_of_ne hDs (Ne.symm hDs0); unfold Vpersp; rw [if_neg hDs0]; let p : ι → ℝ := fun k => w k * D k / Ds
    let t : ι → ℝ := fun k => if D k = 0 then 0 else I k / D k
    have hp_nn : ∀ k ∈ s, 0 ≤ p k := fun k hk => div_nonneg (mul_nonneg (hw k hk) (hD k hk)) hDs_pos.le
    have hp_sum : ∑ k ∈ s, p k = 1 := by dsimp [p]; rw [← Finset.sum_div]; exact div_self hDs0
    have ht_mem : ∀ k ∈ s, t k ∈ Set.Icc (0 : ℝ) 1 := fun k hk => by
      dsimp [t]; split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < D k := lt_of_le_of_ne (hD k hk) (Ne.symm h0); exact ⟨div_nonneg (hI k hk) hpos.le, (div_le_one hpos).mpr (hID k hk)⟩
    have hjens := vfn_strictConcaveOn.concaveOn.le_map_sum hp_nn hp_sum ht_mem; simp only [smul_eq_mul] at hjens
    have hpt_sum : ∑ k ∈ s, p k * t k = Is / Ds := by
      have hpt : ∀ k ∈ s, p k * t k = w k * I k / Ds := fun k hk => by
        dsimp [p, t]; split_ifs with h0
        · have hIk0 : I k = 0 := le_antisymm (h0 ▸ hID k hk) (hI k hk); simp [hIk0]
        · field_simp [h0, hDs_pos.ne']
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
    rw [hpt_sum] at hjens; have hmul := mul_le_mul_of_nonneg_left hjens hDs_pos.le; rw [Finset.mul_sum] at hmul; refine le_trans ?_ hmul
    refine Finset.sum_le_sum fun k hk => ?_
    dsimp [p, t]; split_ifs with h0
    · simp [h0]
    · have : Ds * (w k * D k / Ds * vfn (I k / D k)) = w k * (D k * vfn (I k / D k)) := by field_simp [hDs_pos.ne']
      linarith
private lemma entF_const_bool {n : ℕ} (b : Bool) : entF (sgn ∘ fun _ : Fin n → Bool => b) = 0 := by
  unfold entF; refine Finset.sum_eq_zero fun S _ => ?_
  have hfh : fh (sgn ∘ fun _ : Fin n → Bool => b) S = if S = ∅ then sgn b else 0 := by
    unfold fh; simp only [Function.comp_apply]; rw [avg_const_mul, avg_chi]; split_ifs <;> ring
  rw [hfh]; split_ifs <;> simp [sgn_sq, negMulLog]
private lemma totInf_const_bool {n : ℕ} (b : Bool) : ∑ i : Fin n, infC (sgn ∘ fun _ : Fin n → Bool => b) i = 0 := by
  rw [← dirE_eq_sum_infC]; unfold dirE; refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : ∀ x, di (sgn ∘ fun _ : Fin n → Bool => b) i x ^ 2 = 0 := fun x => by unfold di; simp
  simp [h0, avg]
private lemma totInf_peel {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    ∑ j : Fin n, infC (sgn ∘ f) j = infC (sgn ∘ f) i +
      ((∑ j : Fin n, infC (sgn ∘ fun x => f (update x i false)) j) +
       (∑ j : Fin n, infC (sgn ∘ fun x => f (update x i true)) j)) / 2 := by
  let f0 : (Fin n → Bool) → Bool := fun x => f (update x i false)
  let f1 : (Fin n → Bool) → Bool := fun x => f (update x i true)
  rw [← dirE_eq_sum_infC, ← dirE_eq_sum_infC, ← dirE_eq_sum_infC, ← avg_di_sq_eq_infC]; unfold dirE
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0_i : avg (fun x => di (sgn ∘ f0) i x ^ 2) = 0 := by
    have : ∀ x, di (sgn ∘ f0) i x ^ 2 = 0 := fun x => by unfold di f0; simp
    simp [this, avg]
  have h1_i : avg (fun x => di (sgn ∘ f1) i x ^ 2) = 0 := by
    have : ∀ x, di (sgn ∘ f1) i x ^ 2 = 0 := fun x => by unfold di f1; simp
    simp [this, avg]
  rw [h0_i, h1_i, zero_add, zero_add, ← Finset.sum_add_distrib, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hpair : ∀ x : Fin n → Bool, di (sgn ∘ f) j x ^ 2 + di (sgn ∘ f) j (fl x i) ^ 2 = di (sgn ∘ f0) j x ^ 2 + di (sgn ∘ f1) j x ^ 2 := fun x => by
    have hcomm : ∀ b c : Bool, update (update x j c) i b = update (update x i b) j c := fun b c => by
      ext k; by_cases hki : k = i
      · subst hki; simp [hji.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    have hd0 : di (sgn ∘ f0) j x = di (sgn ∘ f) j (update x i false) := by unfold di f0; simp only [Function.comp_apply, hcomm]
    have hd1 : di (sgn ∘ f1) j x = di (sgn ∘ f) j (update x i true) := by unfold di f1; simp only [Function.comp_apply, hcomm]
    rw [hd0, hd1]; unfold fl; cases hxi : x i
    · have hf : update x i false = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
      simp [hf]
    · have ht : update x i true = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
      simp [ht]; ring
  have havg_eq := congrArg avg (funext hpair); rw [avg_add, avg_add, avg_flip i (fun x => di (sgn ∘ f) j x ^ 2)] at havg_eq; linarith
private lemma dt_ind_core {n : ℕ} (f : (Fin n → Bool) → Bool) (x y z : ℝ)
    (hDT : ∀ T : ((Fin n → Bool) → Bool) → ℝ → ℝ → ℝ → Prop, (∀ b, T (fun _ => b) 0 0 0) →
      (∀ (g : (Fin n → Bool) → Bool) (i : Fin n) (d q w : Bool → ℝ), (∀ b, T (fun u => g (update u i b)) (d b) (q b) (w b)) →
        T g (1 + (d false + d true) / 2)
          ((entF (sgn ∘ g) - (entF (sgn ∘ fun u => g (update u i false)) + entF (sgn ∘ fun u => g (update u i true))) / 2) + (q false + q true) / 2)
          (infC (sgn ∘ g) i + (w false + w true) / 2)) →
      T f x y z) :
    let t := ∑ j : Fin n, infC (sgn ∘ f) j
    entF (sgn ∘ f) = y ∧ t = z ∧ 0 ≤ t ∧ t ≤ x ∧ entF (sgn ∘ f) ≤ Vpersp x t := by
  let Inv : ((Fin n → Bool) → Bool) → ℝ → ℝ → ℝ → Prop := fun g D Q W =>
    let t := ∑ j : Fin n, infC (sgn ∘ g) j; entF (sgn ∘ g) = Q ∧ t = W ∧ 0 ≤ t ∧ t ≤ D ∧ entF (sgn ∘ g) ≤ Vpersp D t
  refine hDT Inv (fun b => ?_) (fun g i d q w ih => ?_)
  · dsimp [Inv]; rw [entF_const_bool, totInf_const_bool]; refine ⟨rfl, rfl, le_rfl, le_rfl, ?_⟩
    unfold Vpersp; simp
  · have h0 := ih false; have h1 := ih true; dsimp [Inv] at h0 h1 ⊢
    have hpeel_H : entF (sgn ∘ g) = (entF (sgn ∘ g) - (entF (sgn ∘ fun u => g (update u i false)) +
        entF (sgn ∘ fun u => g (update u i true))) / 2) + (q false + q true) / 2 := by linarith [h0.1, h1.1]
    have hpeel_I : ∑ j : Fin n, infC (sgn ∘ g) j = infC (sgn ∘ g) i + (w false + w true) / 2 := by rw [totInf_peel g i, h0.2.1, h1.2.1]
    have hI_nn : 0 ≤ ∑ j : Fin n, infC (sgn ∘ g) j := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hIi_nn : 0 ≤ infC (sgn ∘ g) i := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hIi_le1 : infC (sgn ∘ g) i ≤ 1 := by
      have hh1 : avg (fun x => (sgn ∘ g) x ^ 2) = 1 := by simp [sgn_sq, avg_const]
      rw [← hh1, ← parseval (sgn ∘ g)]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hI_le_D : ∑ j : Fin n, infC (sgn ∘ g) j ≤ 1 + (d false + d true) / 2 := by rw [totInf_peel g i]; linarith [h0.2.2.2.1, h1.2.2.2.1]
    refine ⟨hpeel_H, hpeel_I, hI_nn, hI_le_D, ?_⟩
    have hh1 : avg (fun x => (sgn ∘ g) x ^ 2) = 1 := by simp [sgn_sq, avg_const]
    have hsc := single_coord_exact (sgn ∘ g) hh1 i
    have hP_le : entF (sgn ∘ g) - (entF (sgn ∘ fun u => g (update u i false)) + entF (sgn ∘ fun u => g (update u i true))) / 2 ≤ Vpersp 1 (infC (sgn ∘ g) i) := by
      unfold Vpersp; rw [if_neg one_ne_zero, one_mul, div_one]; have hsc2 := hsc.2.1
      change entF (sgn ∘ g) - _ + (_ - (entF (sgn ∘ fun u => g (update u i false)) + entF (sgn ∘ fun u => g (update u i true))) / 2) ≤ vfn (infC (sgn ∘ g) i) at hsc2
      linarith
    let w3 : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]; let D3 : Fin 3 → ℝ := ![1, d false, d true]
    let I3 : Fin 3 → ℝ := ![infC (sgn ∘ g) i, ∑ j, infC (sgn ∘ fun u => g (update u i false)) j, ∑ j, infC (sgn ∘ fun u => g (update u i true)) j]
    have hpersp := Vpersp_concave_sum Finset.univ w3 D3 I3
      (fun k _ => by fin_cases k <;> norm_num [w3])
      (fun k _ => by fin_cases k <;> simp [I3, hIi_nn, h0.2.2.1, h1.2.2.1])
      (fun k _ => by fin_cases k <;> simp [I3, D3, hIi_le1, h0.2.2.2.1, h1.2.2.2.1])
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, w3, D3, I3] at hpersp
    have hDsum : 1 * 1 + 1 / 2 * d false + 1 / 2 * d true = 1 + (d false + d true) / 2 := by ring
    have hIsum : 1 * infC (sgn ∘ g) i + 1 / 2 * (∑ j, infC (sgn ∘ fun u => g (update u i false)) j) +
        1 / 2 * (∑ j, infC (sgn ∘ fun u => g (update u i true)) j) = ∑ j, infC (sgn ∘ g) j := by
      rw [totInf_peel g i]; ring
    rw [hDsum, hIsum] at hpersp; linarith [h0.2.2.2.2, h1.2.2.2.2]
private lemma dt_bd_of_Vpersp {D I H : ℝ} (hIpos : 0 < I) (hID : I ≤ D) (hHV : H ≤ Vpersp D I) :
    0 < D ∧ H ≤ D * vfn (I / D) ∧ D * vfn (I / D) ≤ (log (D / I) + 3) * I := by
  have hDpos : 0 < D := lt_of_lt_of_le hIpos hID; have hV : Vpersp D I = D * vfn (I / D) := by unfold Vpersp; rw [if_neg hDpos.ne']
  rw [hV] at hHV; refine ⟨hDpos, hHV, ?_⟩
  have hv := vfn_le_L_add_three (div_nonneg hIpos.le hDpos.le) ((div_le_one hDpos).mpr hID); have hmul := mul_le_mul_of_nonneg_left hv hDpos.le
  have hrhs : D * (negMulLog (I / D) + 3 * (I / D)) = (log (D / I) + 3) * I := by
    unfold negMulLog; rw [log_div hIpos.ne' hDpos.ne', log_div hDpos.ne' hIpos.ne']; field_simp [hDpos.ne']; ring
  linarith

/-! ### Part 4: Theorem 3 (`OP1-2A` — Exact Real-Sharp Bound & `[1/2, 1]` / Record-Breaker Closures) -/
private lemma ent_pair_convex_unnorm {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    let A := ∑ y, w y * a y; let B := ∑ y, w y * b y
    negMulLog (A + B) - negMulLog A - negMulLog B ≤
      ∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) := by
  intro A B; have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y)
  by_cases hAB0 : A + B = 0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [hA0, hB0]; simp only [add_zero, negMulLog_zero, sub_self]
    have hzero : ∀ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) = 0 := fun y => by
      have h1 : w y * a y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hw z) (ha z)).mp hA0 y (Finset.mem_univ y)
      have h2 : w y * b y = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (hw z) (hb z)).mp hB0 y (Finset.mem_univ y)
      rcases mul_eq_zero.mp h1 with hwy | hay
      · rw [hwy, zero_mul]
      · rcases mul_eq_zero.mp h2 with hwy | hby
        · rw [hwy, zero_mul]
        · rw [hay, hby]; simp [negMulLog]
    rw [Finset.sum_eq_zero fun y _ => hzero y]
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB0)
  have h1 : ∀ (c : ι → ℝ), (∀ y, 0 ≤ c y) → (∀ y, c y ≤ a y + b y) → ∀ y : ι, w y * c y * log ((∑ z, w z * c z) / (A + B)) ≤
      w y * c y * log (c y / (a y + b y)) + w y * ((∑ z, w z * c z) / (A + B) * (a y + b y) - c y) := fun c hc hcle y => by
    set C : ℝ := ∑ z, w z * c z; have hC_nn : 0 ≤ C := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hc z)
    by_cases hwy : w y * c y = 0
    · rw [hwy, zero_mul, zero_mul, zero_add]; rcases mul_eq_zero.mp hwy with hw0 | hc0
      · rw [hw0, zero_mul]
      · rw [hc0, sub_zero]; exact mul_nonneg (hw y) (mul_nonneg (div_nonneg hC_nn hAB_pos.le) (add_nonneg (ha y) (hb y)))
    · have hw_pos : 0 < w y := lt_of_le_of_ne (hw y) fun h => hwy (by rw [← h, zero_mul])
      have hc_pos : 0 < c y := lt_of_le_of_ne (hc y) fun h => hwy (by rw [← h, mul_zero])
      have hab_pos : 0 < a y + b y := lt_of_lt_of_le hc_pos (hcle y)
      have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hw_pos hc_pos)
        (Finset.single_le_sum (f := fun z => w z * c z) (fun z _ => mul_nonneg (hw z) (hc z)) (Finset.mem_univ y))
      have hlog := log_le_sub_one_of_pos (div_pos (div_pos hC_pos hAB_pos) (div_pos hc_pos hab_pos))
      rw [log_div (div_pos hC_pos hAB_pos).ne' (div_pos hc_pos hab_pos).ne'] at hlog; have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hw_pos hc_pos).le
      have hsimp : w y * c y * ((C / (A + B)) / (c y / (a y + b y)) - 1) = w y * (C / (A + B) * (a y + b y) - c y) := by
        field_simp [hc_pos.ne', hAB_pos.ne', hab_pos.ne']
      linarith
  have hsum_a := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 a ha (fun z => by linarith [hb z]) y
  have hsum_b := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 b hb (fun z => by linarith [ha z]) y
  simp_rw [Finset.sum_add_distrib] at hsum_a hsum_b
  have hcancel : (∑ y, w y * (A / (A + B) * (a y + b y) - a y)) + (∑ y, w y * (B / (A + B) * (a y + b y) - b y)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun y _ => ?_
    have h1' : A / (A + B) + B / (A + B) = 1 := by field_simp [hAB_pos.ne']
    have h2' : w y * (A / (A + B) * (a y + b y) - a y) + w y * (B / (A + B) * (a y + b y) - b y) = w y * ((A / (A + B) + B / (A + B) - 1) * (a y + b y)) := by ring
    rw [h2', h1']; ring
  have hL_eq : (∑ y, w y * a y * log (A / (A + B))) + (∑ y, w y * b y * log (B / (A + B))) = negMulLog (A + B) - negMulLog A - negMulLog B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; change A * log (A / (A + B)) + B * log (B / (A + B)) = _; simp only [negMulLog]; by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := by linarith
      rw [hA0, zero_add, log_div hB0 hB0]; ring
    · by_cases hB0 : B = 0
      · rw [hB0, add_zero, log_div hA0 hA0]; ring
      · rw [log_div hA0 hAB_pos.ne', log_div hB0 hAB_pos.ne']; ring
  have hR_eq : (∑ y, w y * a y * log (a y / (a y + b y))) + (∑ y, w y * b y * log (b y / (a y + b y))) =
      ∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [negMulLog]; by_cases hab0 : a y + b y = 0
    · have ha0 : a y = 0 := by linarith [ha y, hb y]
      have hb0 : b y = 0 := by linarith [ha y, hb y]
      rw [ha0, hb0]; ring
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
    negMulLog ((A + B) / 2) - (negMulLog A + negMulLog B) / 2 ≤
      ∑ y, w y * (negMulLog ((a y + b y) / 2) - (negMulLog (a y) + negMulLog (b y)) / 2) := by
  intro A B
  have hphi : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → negMulLog ((x + y) / 2) - (negMulLog x + negMulLog y) / 2 =
      (x + y) / 2 * log 2 + (negMulLog (x + y) - negMulLog x - negMulLog y) / 2 := fun x y hx hy => by
    by_cases hxy : x + y = 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      simp [hx0, hy0, negMulLog]
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy); simp only [negMulLog]; rw [log_div hxy_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y)
  have hbase := ent_pair_convex_unnorm w a b hw ha hb; rw [hphi A B hA_nn hB_nn]
  have hrhs : ∑ y, w y * (negMulLog ((a y + b y) / 2) - (negMulLog (a y) + negMulLog (b y)) / 2) =
      (A + B) / 2 * log 2 + (∑ y, w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y))) / 2 := by
    have h1' : ∑ y, w y * (negMulLog ((a y + b y) / 2) - (negMulLog (a y) + negMulLog (b y)) / 2) =
        ∑ y, (w y * ((a y + b y) / 2 * log 2) + w y * (negMulLog (a y + b y) - negMulLog (a y) - negMulLog (b y)) / 2) :=
      Finset.sum_congr rfl fun y _ => by rw [hphi (a y) (b y) (ha y) (hb y)]; ring
    rw [h1', Finset.sum_add_distrib, ← Finset.sum_div]; congr 1; dsimp [A, B]; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrhs]; linarith
private lemma ent_tensorize : ∀ (n : ℕ) (u : (Fin n → Bool) → ℝ), (∀ z, 0 ≤ u z) →
    negMulLog (avg u) - avg (fun z => negMulLog (u z)) ≤
      ∑ i : Fin n, avg fun z =>
        negMulLog ((u z + u (fl z i)) / 2) - (negMulLog (u z) + negMulLog (u (fl z i))) / 2 := by
  intro n; induction n with
  | zero =>
    intro u _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : avg u = u default := by unfold avg; rw [pow_zero, one_mul, Fintype.sum_unique]; congr 1; exact Subsingleton.elim _ _
    have h2 : avg (fun z => negMulLog (u z)) = negMulLog (u default) := by unfold avg; rw [pow_zero, one_mul, Fintype.sum_unique]; congr 2; exact Subsingleton.elim _ _
    rw [h1, h2]; linarith
  | succ n ih =>
    intro u hu; let u0 : (Fin n → Bool) → ℝ := fun y => u (Fin.cons false y)
    let u1 : (Fin n → Bool) → ℝ := fun y => u (Fin.cons true y)
    have hpair := ent_pair_convex (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) u0 u1 (fun _ => by positivity) (fun _ => hu _) (fun _ => hu _)
    have hA_eq : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * u0 y = avg u0 := by unfold avg; rw [Finset.mul_sum]
    have hB_eq : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * u1 y = avg u1 := by unfold avg; rw [Finset.mul_sum]
    dsimp only at hpair; rw [hA_eq, hB_eq] at hpair
    have hhead : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * (negMulLog ((u0 y + u1 y) / 2) - (negMulLog (u0 y) + negMulLog (u1 y)) / 2) =
        avg fun z => negMulLog ((u z + u (fl z 0)) / 2) - (negMulLog (u z) + negMulLog (u (fl z 0))) / 2 := by
      rw [avg_cons]; have hfl0 : ∀ y : Fin n → Bool, fl (Fin.cons false y) 0 = Fin.cons true y := fun y => by ext k; refine Fin.cases ?_ ?_ k <;> simp [fl]
      have hfl1 : ∀ y : Fin n → Bool, fl (Fin.cons true y) 0 = Fin.cons false y := fun y => by ext k; refine Fin.cases ?_ ?_ k <;> simp [fl]
      simp_rw [hfl0, hfl1]
      have hcomm : avg (fun y => negMulLog ((u1 y + u0 y) / 2) - (negMulLog (u1 y) + negMulLog (u0 y)) / 2) =
          avg (fun y => negMulLog ((u0 y + u1 y) / 2) - (negMulLog (u0 y) + negMulLog (u1 y)) / 2) :=
        congrArg avg (funext fun y => by rw [add_comm (u1 y), add_comm (negMulLog (u1 y))])
      change _ = (avg (fun y => negMulLog ((u0 y + u1 y) / 2) - (negMulLog (u0 y) + negMulLog (u1 y)) / 2) +
          avg (fun y => negMulLog ((u1 y + u0 y) / 2) - (negMulLog (u1 y) + negMulLog (u0 y)) / 2)) / 2
      rw [hcomm]; unfold avg; rw [Finset.mul_sum]; ring
    have htail : ∀ i : Fin n,
        (avg (fun y => negMulLog ((u0 y + u0 (fl y i)) / 2) - (negMulLog (u0 y) + negMulLog (u0 (fl y i))) / 2) +
         avg (fun y => negMulLog ((u1 y + u1 (fl y i)) / 2) - (negMulLog (u1 y) + negMulLog (u1 (fl y i))) / 2)) / 2 =
        avg fun z => negMulLog ((u z + u (fl z i.succ)) / 2) - (negMulLog (u z) + negMulLog (u (fl z i.succ))) / 2 := fun i => by
      rw [avg_cons]
      have hfl_s : ∀ (b : Bool) (y : Fin n → Bool), fl (Fin.cons b y) i.succ = Fin.cons b (fl y i) := fun b y => by
        ext k; refine Fin.cases ?_ (fun j => ?_) k
        · simp only [fl, Fin.cons_zero]; exact Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
        · by_cases hji : j = i
          · subst hji; simp [fl]
          · simp [fl, hji]
      simp_rw [hfl_s]; rfl
    rw [Fin.sum_univ_succ, avg_cons u, avg_cons (fun z => negMulLog (u z))]
    have hsum_tail : ∑ i : Fin n, avg (fun z => negMulLog ((u z + u (fl z i.succ)) / 2) - (negMulLog (u z) + negMulLog (u (fl z i.succ))) / 2) =
        ((∑ i : Fin n, avg (fun y => negMulLog ((u0 y + u0 (fl y i)) / 2) - (negMulLog (u0 y) + negMulLog (u0 (fl y i))) / 2)) +
         (∑ i : Fin n, avg (fun y => negMulLog ((u1 y + u1 (fl y i)) / 2) - (negMulLog (u1 y) + negMulLog (u1 (fl y i))) / 2))) / 2 := by
      symm; rw [← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => htail i
    linarith [ih u0 (fun _ => hu _), ih u1 (fun _ => hu _)]
private noncomputable def Fpersp (x y : ℝ) : ℝ := if x + y = 0 then 0 else (x + y) * gphi (y / (x + y))
private lemma Fpersp_concave_sum {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) :
    ∑ k ∈ s, w k * Fpersp (a k) (b k) ≤ Fpersp (∑ k ∈ s, w k * a k) (∑ k ∈ s, w k * b k) := by
  set A := ∑ k ∈ s, w k * a k; set B := ∑ k ∈ s, w k * b k; have hA : 0 ≤ A := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (ha k hk)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hb k hk)
  by_cases hAB : A + B = 0
  · have hzero : ∀ k ∈ s, w k * Fpersp (a k) (b k) = 0 := fun k hk => by
      have hsum0 : ∑ j ∈ s, w j * (a j + b j) = 0 := by simp_rw [mul_add, Finset.sum_add_distrib]; exact hAB
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (add_nonneg (ha j hj) (hb j hj))).mp hsum0 k hk
      rcases mul_eq_zero.mp hterm0 with hwk | habk
      · rw [hwk, zero_mul]
      · unfold Fpersp; rw [if_pos habk, mul_zero]
    rw [Finset.sum_eq_zero hzero]; unfold Fpersp; rw [if_pos hAB]
  · have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB); unfold Fpersp; rw [if_neg hAB]; let p : ι → ℝ := fun k => w k * (a k + b k) / (A + B)
    let t : ι → ℝ := fun k => if a k + b k = 0 then 0 else b k / (a k + b k)
    have hp_nn : ∀ k ∈ s, 0 ≤ p k := fun k hk => div_nonneg (mul_nonneg (hw k hk) (add_nonneg (ha k hk) (hb k hk))) hAB_pos.le
    have hp_sum : ∑ k ∈ s, p k = 1 := by dsimp [p]; rw [← Finset.sum_div]; simp_rw [mul_add, Finset.sum_add_distrib]; exact div_self hAB
    have ht_mem : ∀ k ∈ s, t k ∈ Set.Icc (0 : ℝ) 1 := fun k hk => by
      dsimp [t]; split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < a k + b k := lt_of_le_of_ne (add_nonneg (ha k hk) (hb k hk)) (Ne.symm h0)
        exact ⟨div_nonneg (hb k hk) hpos.le, (div_le_one hpos).mpr (by linarith [ha k hk])⟩
    have hjens := gphi_strictConcaveOn.concaveOn.le_map_sum hp_nn hp_sum ht_mem; simp only [smul_eq_mul] at hjens
    have hpt_sum : ∑ k ∈ s, p k * t k = B / (A + B) := by
      have hpt : ∀ k ∈ s, p k * t k = w k * b k / (A + B) := fun k hk => by
        dsimp [p, t]; split_ifs with h0
        · have hb0 : b k = 0 := by linarith [ha k hk, hb k hk]
          simp [hb0]
        · field_simp [h0, hAB_pos.ne']
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
    rw [hpt_sum] at hjens; have hmul := mul_le_mul_of_nonneg_left hjens hAB_pos.le; rw [Finset.mul_sum] at hmul; refine le_trans ?_ hmul
    refine Finset.sum_le_sum fun k hk => ?_
    dsimp [p, t]; split_ifs with h0
    · simp [h0]
    · have : (A + B) * (w k * (a k + b k) / (A + B) * gphi (b k / (a k + b k))) =
          w k * ((a k + b k) * gphi (b k / (a k + b k))) := by field_simp [hAB_pos.ne']
      linarith
private lemma fh_shift_expand {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) (z : Fin n → Bool) :
    fh (fun x => a x * a (x ∆ z)) U = ∑ R : Finset (Fin n), fh a (R ∆ U) * fh a R * chi R z := by
  have hexp : ∀ x, a x * a (x ∆ z) * chi U x = ∑ T : Finset (Fin n), ∑ R : Finset (Fin n), fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x) := fun x => by
    conv_lhs => rw [fourier_inversion a x, fourier_inversion a (x ∆ z)]
    rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun R _ => ?_
    rw [chi_symmDiff R x z, ← chi_mul_chi T U x]; ring
  change avg (fun x => a x * a (x ∆ z) * chi U x) = _
  simp_rw [hexp, avg_sum]
  have hinner : ∀ T : Finset (Fin n), ∑ R : Finset (Fin n), avg (fun x => fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x)) =
      fh a T * fh a (T ∆ U) * chi (T ∆ U) z := fun T => by
    have hR : ∀ R : Finset (Fin n), avg (fun x => fh a T * fh a R * chi R z * (chi (T ∆ U) x * chi R x)) =
        if R = T ∆ U then fh a T * fh a (T ∆ U) * chi (T ∆ U) z else 0 := fun R => by
      rw [avg_const_mul, avg_chi_mul_chi]; by_cases h : R = T ∆ U
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]; ring
    simp_rw [hR, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  exact Finset.sum_bij (fun T _ => T ∆ U) (fun _ _ => Finset.mem_univ _)
    (fun T1 _ T2 _ h => by have := congrArg (· ∆ U) h; simpa using this)
    (fun R _ => ⟨R ∆ U, Finset.mem_univ _, by simp⟩) (fun T _ => by rw [symmDiff_symmDiff_cancel_right])
private lemma fh_hU_coeff {n : ℕ} (a : (Fin n → Bool) → ℝ) (U R : Finset (Fin n)) : fh (fun z => fh (fun x => a x * a (x ∆ z)) U) R = fh a (R ∆ U) * fh a R := by
  change avg (fun z => fh (fun x => a x * a (x ∆ z)) U * chi R z) = _
  simp_rw [fh_shift_expand, Finset.sum_mul]; rw [avg_sum]
  have hQ : ∀ Q : Finset (Fin n), avg (fun z => fh a (Q ∆ U) * fh a Q * chi Q z * chi R z) = if Q = R then fh a (R ∆ U) * fh a R else 0 := fun Q => by
    have hmul : (fun z => fh a (Q ∆ U) * fh a Q * chi Q z * chi R z) = fun z => (fh a (Q ∆ U) * fh a Q) * (chi Q z * chi R z) := funext fun z => by ring
    rw [hmul, avg_const_mul, avg_chi_mul_chi]; split_ifs with h <;> simp [h]
  simp_rw [hQ, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem thm3_op1_2a {n : ℕ} (a : (Fin n → Bool) → ℝ) (ha1 : avg (fun x => a x ^ 2) = 1) :
    let c z U := fh (fun x => a x * a (x ∆ z)) U ^ 2
    let Ez := (∑ U, negMulLog (avg (c · U))) - avg fun z => ∑ U, negMulLog (c z U)
    let S1 := ∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z =>
      negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2
    let t := ∑ j : Fin n, infC a j
    Ez ≤ S1 ∧ S1 ≤ ∑ j : Fin n, Phifn (infC a j) ∧
    ((∀ j, infC a j = 0 ∨ 1 / 2 ≤ infC a j) → S1 ≤ 2 * log 2 * t) ∧
    S1 ≤ 2 * log 2 * t + (2 - 2 * log 2) * ∑ j : Fin n with infC a j < 1 / 2, infC a j ^ 2 ∧
    ∀ M ≥ 0, (∀ j, infC a j ≤ M) → S1 ≤ (2 * log 2 + (2 - 2 * log 2) * M) * t := by
  intro c Ez S1 t; have hsum_sq : ∑ S : Finset (Fin n), fh a S ^ 2 = 1 := by rw [parseval, ha1]
  have hEz_le_S1 : Ez ≤ S1 := by
    dsimp [Ez, S1]; rw [avg_sum, ← Finset.sum_sub_distrib, Finset.sum_comm]; exact Finset.sum_le_sum fun U _ => ent_tensorize n (fun z => c z U) (fun _ => sq_nonneg _)
  let hU : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U z => fh (fun x => a x * a (x ∆ z)) U
  have havg_c : ∀ U : Finset (Fin n), avg (fun z => c z U) = ∑ T : Finset (Fin n), fh a T ^ 2 * fh a (T ∆ U) ^ 2 := fun U => by
    change avg (fun z => hU U z ^ 2) = _
    rw [← parseval (hU U)]; have hR : ∀ R : Finset (Fin n), fh (hU U) R ^ 2 = fh a (R ∆ U) ^ 2 * fh a R ^ 2 := fun R => by dsimp [hU]; rw [fh_hU_coeff]; ring
    simp_rw [hR]
    exact Finset.sum_bij (fun R _ => R ∆ U) (fun _ _ => Finset.mem_univ _)
      (fun r1 _ r2 _ h => by have := congrArg (· ∆ U) h; simpa using this)
      (fun T _ => ⟨T ∆ U, Finset.mem_univ _, by simp⟩) (fun R _ => by simp)
  have hcoord : ∀ j : Fin n,
      ∑ U : Finset (Fin n), avg (fun z =>
        negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) ≤
      Phifn (infC a j) := fun j => by
    set q := infC a j; have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hq1 : q ≤ 1 := by rw [← hsum_sq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hcomp : ∑ S : Finset (Fin n) with j ∉ S, fh a S ^ 2 = 1 - q := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => j ∈ S) (fun S => fh a S ^ 2)
      dsimp [q, infC]; linarith
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => j ∈ U)]
    have hA : ∑ U with j ∈ U, avg (fun z =>
          negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) ≤
        2 * log 2 * (q * (1 - q)) := by
      have hpt_le : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → negMulLog ((x + y) / 2) - (negMulLog x + negMulLog y) / 2 ≤ ((x + y) / 2) * log 2 := fun x y hx hy => by
        by_cases hxy : x + y = 0
        · have hx0 : x = 0 := by linarith
          have hy0 : y = 0 := by linarith
          simp [hx0, hy0, negMulLog]
        · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy); simp only [negMulLog]; rw [log_div hxy_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
          have hx_l : x * log x ≤ x * log (x + y) := by
            rcases eq_or_lt_of_le hx with rfl | hxp; · simp
            · exact mul_le_mul_of_nonneg_left (log_le_log hxp (by linarith)) hxp.le
          have hy_l : y * log y ≤ y * log (x + y) := by
            rcases eq_or_lt_of_le hy with rfl | hyp; · simp
            · exact mul_le_mul_of_nonneg_left (log_le_log hyp (by linarith)) hyp.le
          linarith
      have hle1 : ∑ U with j ∈ U, avg (fun z =>
            negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) ≤
          log 2 * ∑ U with j ∈ U, avg (fun z => c z U) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun U _ => ?_
        have havg_mid : avg (fun z => ((c z U + c (fl z j) U) / 2) * log 2) = log 2 * avg (fun z => c z U) := by
          have h1 : avg (fun z => ((c z U + c (fl z j) U) / 2) * log 2) = (log 2 / 2) * (avg (fun z => c z U) + avg (fun z => c (fl z j) U)) := by
            rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
          rw [avg_flip j (fun z => c z U)] at h1; linarith
        rw [← havg_mid]; exact avg_mono fun z => hpt_le _ _ (sq_nonneg _) (sq_nonneg _)
      have hsum_in : ∑ U with j ∈ U, avg (fun z => c z U) = 2 * (q * (1 - q)) := by
        simp_rw [havg_c]; rw [Finset.sum_comm]
        have hT : ∀ T : Finset (Fin n), ∑ U with j ∈ U, fh a T ^ 2 * fh a (T ∆ U) ^ 2 = if j ∈ T then fh a T ^ 2 * (1 - q) else fh a T ^ 2 * q := fun T => by
          rw [← Finset.mul_sum]; by_cases hjT : j ∈ T
          · rw [if_pos hjT]; congr 1; rw [← hcomp]
            exact Finset.sum_bij (fun U _ => T ∆ U)
              (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hU).2]⟩)
              (fun u1 _ u2 _ h => by have := congrArg (T ∆ ·) h; simpa using this)
              (fun S hS => ⟨T ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hS).2]⟩, by simp⟩)
              (fun _ _ => rfl)
          · rw [if_neg hjT]; congr 1; dsimp [q, infC]
            exact Finset.sum_bij (fun U _ => T ∆ U)
              (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hU).2]⟩)
              (fun u1 _ u2 _ h => by have := congrArg (T ∆ ·) h; simpa using this)
              (fun S hS => ⟨T ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjT, (Finset.mem_filter.mp hS).2]⟩, by simp⟩)
              (fun _ _ => rfl)
        simp_rw [hT, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => j ∈ T)]
        have h1 : ∑ T with j ∈ T, (if j ∈ T then fh a T ^ 2 * (1 - q) else fh a T ^ 2 * q) = q * (1 - q) := by
          rw [Finset.sum_congr rfl fun T hT => if_pos (Finset.mem_filter.mp hT).2, ← Finset.sum_mul]; rfl
        have h2 : ∑ T with j ∉ T, (if j ∈ T then fh a T ^ 2 * (1 - q) else fh a T ^ 2 * q) = (1 - q) * q := by
          rw [Finset.sum_congr rfl fun T hT => if_neg (Finset.mem_filter.mp hT).2, ← Finset.sum_mul, hcomp]
        rw [h1, h2]; ring
      rw [hsum_in] at hle1; linarith
    have hB : ∑ U with j ∉ U, avg (fun z =>
          negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) ≤
        Fpersp ((1 - q) ^ 2) (q ^ 2) := by
      let α : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U z => (hU U z + hU U (fl z j)) / 2
      let β : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U z => (hU U z - hU U (fl z j)) / 2
      have hpt : ∀ U z, negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2 = Fpersp (α U z ^ 2) (β U z ^ 2) := fun U z => by
        have h1 : α U z + β U z = hU U z := by dsimp [α, β]; ring
        have h2 : α U z - β U z = hU U (fl z j) := by dsimp [α, β]; ring
        have hpar : (c z U + c (fl z j) U) / 2 = α U z ^ 2 + β U z ^ 2 := by dsimp [c, hU, α, β]; ring
        change negMulLog ((hU U z ^ 2 + hU U (fl z j) ^ 2) / 2) - (negMulLog (hU U z ^ 2) + negMulLog (hU U (fl z j) ^ 2)) / 2 = _
        rw [show (hU U z ^ 2 + hU U (fl z j) ^ 2) / 2 = α U z ^ 2 + β U z ^ 2 from hpar, ← h1, ← h2]; rw [pair_ent_eq_gphi]; unfold Fpersp; split_ifs with h0
        · rw [h0, zero_mul]
        · rfl
      have hle1 : ∑ U with j ∉ U, avg (fun z =>
            negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) =
          ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin n) => j ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            (2 : ℝ)⁻¹ ^ n * Fpersp (α p.1 p.2 ^ 2) (β p.1 p.2 ^ 2) := by
        rw [Finset.sum_product]; refine Finset.sum_congr rfl fun U _ => ?_
        unfold avg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [hpt]
      have hjens := Fpersp_concave_sum
        ((Finset.univ.filter (fun U : Finset (Fin n) => j ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)))
        (fun _ => (2 : ℝ)⁻¹ ^ n) (fun p => α p.1 p.2 ^ 2) (fun p => β p.1 p.2 ^ 2)
        (fun _ _ => by positivity) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      have hsum_α : ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin n) => j ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            (2 : ℝ)⁻¹ ^ n * α p.1 p.2 ^ 2 = (1 - q) ^ 2 := by
        rw [Finset.sum_product]
        have hU_α : ∀ U : Finset (Fin n), ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * α U z ^ 2 = ∑ R : Finset (Fin n) with j ∉ R, fh a (R ∆ U) ^ 2 * fh a R ^ 2 := fun U => by
          rw [← Finset.mul_sum]; change avg (fun z => α U z ^ 2) = _; rw [← parseval (α U)]
          have hfh_α : ∀ R, fh (α U) R = if j ∈ R then 0 else fh (hU U) R := fun R => by
            change avg (fun z => (hU U z + hU U (fl z j)) / 2 * chi R z) = _
            have hsp : (fun z => (hU U z + hU U (fl z j)) / 2 * chi R z) =
                fun z => (1 / 2 : ℝ) * (hU U z * chi R z + hU U (fl z j) * chi R z) := funext fun _ => by ring
            rw [hsp, avg_const_mul, avg_add]; change (1 / 2 : ℝ) * (fh (hU U) R + fh (fun z => hU U (fl z j)) R) = _
            rw [fh_fl]; by_cases hjR : j ∈ R
            · simp [hjR]
            · simp [hjR]; ring
          have hsq : ∀ R, fh (α U) R ^ 2 = if j ∉ R then fh a (R ∆ U) ^ 2 * fh a R ^ 2 else 0 := fun R => by
            rw [hfh_α R]; by_cases hjR : j ∈ R
            · simp [hjR]
            · simp only [hjR, ite_false, not_false_eq_true, ite_true]; dsimp [hU]; rw [fh_hU_coeff]; ring
          simp_rw [hsq, ← Finset.sum_filter]
        simp_rw [hU_α]; rw [Finset.sum_comm]
        have hR : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => j ∉ R), ∑ U with j ∉ U, fh a (R ∆ U) ^ 2 * fh a R ^ 2 = (1 - q) * fh a R ^ 2 := fun R hR => by
          have hjR := (Finset.mem_filter.mp hR).2; rw [← Finset.sum_mul, ← hcomp]; congr 1
          exact Finset.sum_bij (fun U _ => R ∆ U)
            (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjR, (Finset.mem_filter.mp hU).2]⟩)
            (fun u1 _ u2 _ h => by have := congrArg (R ∆ ·) h; simpa using this)
            (fun S hS => ⟨R ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjR, (Finset.mem_filter.mp hS).2]⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [Finset.sum_congr rfl hR, ← Finset.mul_sum, hcomp, sq]
      have hsum_β : ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin n) => j ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)), (2 : ℝ)⁻¹ ^ n * β p.1 p.2 ^ 2 = q ^ 2 := by
        rw [Finset.sum_product]
        have hU_β : ∀ U : Finset (Fin n), ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * β U z ^ 2 = ∑ R : Finset (Fin n) with j ∈ R, fh a (R ∆ U) ^ 2 * fh a R ^ 2 := fun U => by
          rw [← Finset.mul_sum]; change avg (fun z => β U z ^ 2) = _; rw [← parseval (β U)]
          have hfh_β : ∀ R, fh (β U) R = if j ∈ R then fh (hU U) R else 0 := fun R => by
            change avg (fun z => (hU U z - hU U (fl z j)) / 2 * chi R z) = _
            have hsp : (fun z => (hU U z - hU U (fl z j)) / 2 * chi R z) =
                fun z => (1 / 2 : ℝ) * (hU U z * chi R z - hU U (fl z j) * chi R z) := funext fun _ => by ring
            rw [hsp, avg_const_mul, avg_sub]; change (1 / 2 : ℝ) * (fh (hU U) R - fh (fun z => hU U (fl z j)) R) = _
            rw [fh_fl]; by_cases hjR : j ∈ R
            · simp [hjR]; ring
            · simp [hjR]
          have hsq : ∀ R, fh (β U) R ^ 2 = if j ∈ R then fh a (R ∆ U) ^ 2 * fh a R ^ 2 else 0 := fun R => by
            rw [hfh_β R]; by_cases hjR : j ∈ R
            · simp only [hjR, ite_true]; dsimp [hU]; rw [fh_hU_coeff]; ring
            · simp [hjR]
          simp_rw [hsq, ← Finset.sum_filter]
        simp_rw [hU_β]; rw [Finset.sum_comm]
        have hR : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => j ∈ R), ∑ U with j ∉ U, fh a (R ∆ U) ^ 2 * fh a R ^ 2 = q * fh a R ^ 2 := fun R hR => by
          have hjR := (Finset.mem_filter.mp hR).2; rw [← Finset.sum_mul]; congr 1; dsimp [q, infC]
          exact Finset.sum_bij (fun U _ => R ∆ U)
            (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjR, (Finset.mem_filter.mp hU).2]⟩)
            (fun u1 _ u2 _ h => by have := congrArg (R ∆ ·) h; simpa using this)
            (fun S hS => ⟨R ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.mem_symmDiff, hjR, (Finset.mem_filter.mp hS).2]⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [Finset.sum_congr rfl hR, ← Finset.mul_sum]; dsimp [q, infC]; rw [sq]
      rw [hle1, ← hsum_α, ← hsum_β]; exact hjens
    have hAB_eq : 2 * log 2 * (q * (1 - q)) + Fpersp ((1 - q) ^ 2) (q ^ 2) = Phifn q := by
      set M := (1 - q) ^ 2 + q ^ 2; have hM_pos : 0 < M := by dsimp [M]; nlinarith [sq_nonneg (2 * q - 1)]
      have hM_eq : M = 1 - 2 * (q - q ^ 2) := by dsimp [M]; ring
      unfold Fpersp gphi Phifn; dsimp only; rw [if_neg hM_pos.ne']
      have hrad : 2 * √(q ^ 2 / M - (q ^ 2 / M) ^ 2) = 2 * (q - q ^ 2) / (1 - 2 * (q - q ^ 2)) := by
        have h1 : q ^ 2 / M - (q ^ 2 / M) ^ 2 = (q * (1 - q) / M) ^ 2 := by dsimp [M]; field_simp [hM_pos.ne']; ring
        rw [h1, sqrt_sq (div_nonneg (mul_nonneg hq0 (by linarith)) hM_pos.le), hM_eq]; ring
      rw [hrad]; ring
    linarith
  have hS1_le_Phi : S1 ≤ ∑ j : Fin n, Phifn (infC a j) := Finset.sum_le_sum fun j _ => hcoord j
  have hS1_quad : S1 ≤ 2 * log 2 * t + (2 - 2 * log 2) * ∑ j : Fin n with infC a j < 1 / 2, infC a j ^ 2 := by
    refine hS1_le_Phi.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj0 : 0 ≤ infC a j := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hj1 : infC a j ≤ 1 := by rw [← hsum_sq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hpb := Phifn_bounds hj0 hj1; by_cases hlt : infC a j < 1 / 2
    · rw [if_pos hlt]; linarith [hpb.2]
    · push Not at hlt; rw [if_neg (not_lt.mpr hlt)]; linarith [hpb.1 hlt]
  refine ⟨hEz_le_S1, hS1_le_Phi, ?_, hS1_quad, ?_⟩
  · intro hhalf
    have hsum0 : ∑ j : Fin n with infC a j < 1 / 2, infC a j ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hlt := (Finset.mem_filter.mp hj).2; rcases hhalf j with h0 | hge
      · simp [h0]
      · linarith
    rw [hsum0, mul_zero, add_zero] at hS1_quad; exact hS1_quad
  · intro M hM hleM; have hlog2_lt : log 2 < 1 := (log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    have hsq_le : ∑ j : Fin n with infC a j < 1 / 2, infC a j ^ 2 ≤ M * t := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun j _ => ?_
      have hj0 : 0 ≤ infC a j := Finset.sum_nonneg fun _ _ => sq_nonneg _
      split_ifs
      · nlinarith [hleM j]
      · exact mul_nonneg hM hj0
    nlinarith

/-! ### Part 5: Theorem 4 (`OP1-2B` — Exact Han-Deficit Identity & Tensor-Additive Hyperplane Bound `B_ZU`) -/
private lemma hU_hyperplane {n : ℕ} (a : (Fin n → Bool) → ℝ) (U : Finset (Fin n)) (z : Fin n → Bool) :
    fh (fun x => a x * a (x ∆ z)) U = chi U z * fh (fun x => a x * a (x ∆ z)) U := by
  unfold fh; conv_lhs => rw [← avg_symmDiff z]
  rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_)
  have hinv : (x ∆ z) ∆ z = x := by ext i; simp [Pi.symmDiff_apply]
  dsimp only; rw [hinv, chi_symmDiff U x z]; ring
private def fsetToBool {n : ℕ} : Finset (Fin n) ≃ (Fin n → Bool) :=
  { toFun := fun Z i => decide (i ∈ Z)
    invFun := fun z => Finset.univ.filter fun i => z i = true
    left_inv := fun Z => by ext i; simp
    right_inv := fun z => by ext i; cases hzi : z i <;> simp [hzi] }
private lemma fsetToBool_insert {n : ℕ} (j : Fin n) (Z : Finset (Fin n)) (hj : j ∉ Z) : fsetToBool (insert j Z) = fl (fsetToBool Z) j := by
  ext i; by_cases hij : i = j
  · subst hij; simp [fsetToBool, fl, hj]
  · simp [fsetToBool, fl, hij]
private lemma han_ineq_unnorm {n : ℕ} (p : Finset (Fin n) → ℝ) (hp0 : ∀ S, 0 ≤ p S) :
    let M := ∑ S, p S
    ∑ i : Fin n, ((∑ S, negMulLog (p S)) - ∑ S with i ∉ S, negMulLog (p S + p (insert i S))) ≤
      (∑ S, negMulLog (p S)) - negMulLog M := by
  intro M; have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => hp0 _
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hp_zero : ∀ S, p S = 0 := fun S => (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hp0 T).mp hM0.symm S (Finset.mem_univ S)
    simp [hp_zero, ← hM0, negMulLog]
  · let q : Finset (Fin n) → ℝ := fun S => p S / M
    have hq0 : ∀ S, 0 ≤ q S := fun S => div_nonneg (hp0 S) hM_pos.le
    have hq1 : ∑ S, q S = 1 := by dsimp [q]; rw [← Finset.sum_div]; exact div_self hM_pos.ne'
    have hhan := han_ineq_finset n q hq0 hq1; have hmul := mul_le_mul_of_nonneg_left hhan hM_pos.le
    have hscale : ∀ S, negMulLog (p S) = M * negMulLog (q S) - p S * log M := fun S => by
      have hp_eq : p S = M * q S := by dsimp [q]; field_simp [hM_pos.ne']
      conv_lhs => rw [hp_eq]
      rw [negMulLog_mul_pos hM_pos (hq0 S), ← hp_eq]
    have hsum_L : ∑ S, negMulLog (p S) = M * ∑ S, negMulLog (q S) - M * log M := by simp_rw [hscale, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
    have hpair_L : ∀ i : Fin n, ∑ S with i ∉ S, negMulLog (p S + p (insert i S)) =
        M * (∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (q S + q (insert i S))) - M * log M := fun i => by
      have hterm : ∀ S : Finset (Fin n), negMulLog (p S + p (insert i S)) = M * negMulLog (q S + q (insert i S)) - (p S + p (insert i S)) * log M := fun S => by
        have heq : p S + p (insert i S) = M * (q S + q (insert i S)) := by dsimp [q]; field_simp [hM_pos.ne']
        conv_lhs => rw [heq]
        rw [negMulLog_mul_pos hM_pos (add_nonneg (hq0 S) (hq0 _)), ← heq]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hfilt_eq : ∑ S with i ∉ S, negMulLog (q S + q (insert i S)) = ∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (q S + q (insert i S)) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by by_cases hi : i ∈ S <;> simp [hi]
      have hsum_M : ∑ S with i ∉ S, (p S + p (insert i S)) = M := by
        rw [Finset.sum_add_distrib, ← sum_filter_insert i p]; have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∉ S) p
        simp only [not_not] at hsp; exact hsp
      rw [hfilt_eq, hsum_M]
    rw [Finset.mul_sum] at hmul
    have hlhs : ∑ i : Fin n, ((∑ S, negMulLog (p S)) - ∑ S with i ∉ S, negMulLog (p S + p (insert i S))) =
        ∑ i : Fin n, M * ((∑ S, negMulLog (q S)) - ∑ S : Finset (Fin n), if i ∈ S then 0 else negMulLog (q S + q (insert i S))) := by
      refine Finset.sum_congr rfl fun i _ => ?_; rw [hsum_L, hpair_L i]; ring
    rw [hlhs]; unfold negMulLog at *; linarith
private theorem thm4_op1_2b {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let s := sgn ∘ f; let c z U := fh (fun x => s x * s (x ∆ z)) U ^ 2
    let Ez := (∑ U, negMulLog (avg (c · U))) - avg fun z => ∑ U, negMulLog (c z U)
    let S1 := ∑ j : Fin n, ∑ U : Finset (Fin n), avg fun z =>
      negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2
    let pz U (Z : Finset (Fin n)) := (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U; let HU := ∑ U : Finset (Fin n), ∑ Z : Finset (Fin n), negMulLog (pz U Z)
    let HZu := HU - ∑ U : Finset (Fin n), ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))
    S1 - Ez = (HU - ∑ U, negMulLog (∑ Z, pz U Z)) - ∑ j : Fin n, (HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) ∧
    0 ≤ HZu ∧ HZu ≤ S1 - Ez := by
  intro s c Ez S1 pz HU HZu; have h2n_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hlog2n : log ((2 : ℝ)⁻¹ ^ n) = -(n : ℝ) * log 2 := by rw [log_pow, log_inv]; ring
  have hparseval_z : ∀ z : Fin n → Bool, ∑ U : Finset (Fin n), c z U = 1 := fun z => by dsimp [c]; rw [parseval]; simp [s, mul_pow, sgn_sq, avg_const]
  have hpz_sum_U : ∀ U : Finset (Fin n), ∑ Z : Finset (Fin n), pz U Z = avg (c · U) := fun U => by
    dsimp [pz, avg]; rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp fsetToBool (c · U)
  have hHU_eq : HU = (avg fun z => ∑ U, negMulLog (c z U)) + (n : ℝ) * log 2 := by
    dsimp [HU, pz]
    have hpt : ∀ U Z, negMulLog ((2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U) =
        (2 : ℝ)⁻¹ ^ n * negMulLog (c (fsetToBool Z) U) + (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U * ((n : ℝ) * log 2) := fun U Z => by
      rw [negMulLog_mul_pos h2n_pos (sq_nonneg _), hlog2n]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
    have h1 : ∑ U, ∑ Z, (2 : ℝ)⁻¹ ^ n * negMulLog (c (fsetToBool Z) U) = avg fun z => ∑ U, negMulLog (c z U) := by
      rw [Finset.sum_comm]; unfold avg; rw [Finset.mul_sum, ← Equiv.sum_comp fsetToBool]; exact Finset.sum_congr rfl fun Z _ => (Finset.mul_sum _ _ _).symm
    have h2 : ∑ U, ∑ Z, (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U * ((n : ℝ) * log 2) = (n : ℝ) * log 2 := by
      rw [Finset.sum_comm]
      have hinner : ∀ Z : Finset (Fin n), ∑ U, (2 : ℝ)⁻¹ ^ n * c (fsetToBool Z) U * ((n : ℝ) * log 2) = (2 : ℝ)⁻¹ ^ n * ((n : ℝ) * log 2) := fun Z => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hparseval_z, mul_one]
      simp_rw [hinner, ← Finset.sum_mul]
      have hcard : ∑ _Z : Finset (Fin n), (2 : ℝ)⁻¹ ^ n = 1 := by
        have := avg_const (n := n) (1 : ℝ); unfold avg at this
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        field_simp
      rw [hcard, one_mul]
    rw [h1, h2]
  have hHzU_eq : HU - ∑ U, negMulLog (∑ Z, pz U Z) = (n : ℝ) * log 2 - Ez := by simp_rw [hpz_sum_U]; rw [hHU_eq]; dsimp [Ez]; ring
  have hHzj_eq : ∀ j : Fin n, HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) =
      log 2 - ∑ U, avg fun z => negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2 := fun j => by
    have hpair_Z : ∀ U : Finset (Fin n), ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) =
        (avg fun z => negMulLog ((c z U + c (fl z j) U) / 2)) + ((n : ℝ) - 1) * log 2 * avg (c · U) := fun U => by
      have h2sum : ∀ Z : Finset (Fin n), j ∉ Z →
          pz U Z + pz U (insert j Z) = (2 * (2 : ℝ)⁻¹ ^ n) * ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) := fun Z hj => by
        dsimp [pz]; rw [fsetToBool_insert j Z hj]; ring
      have h2pos : (0 : ℝ) < 2 * (2 : ℝ)⁻¹ ^ n := by positivity
      have hlog2 : log (2 * (2 : ℝ)⁻¹ ^ n) = (1 - (n : ℝ)) * log 2 := by rw [log_mul (by norm_num) h2n_pos.ne', hlog2n]; ring
      have hpt : ∀ Z ∈ Finset.univ.filter (fun Z : Finset (Fin n) => j ∉ Z), negMulLog (pz U Z + pz U (insert j Z)) =
          (2 * (2 : ℝ)⁻¹ ^ n) * negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) +
          ((n : ℝ) - 1) * log 2 * (pz U Z + pz U (insert j Z)) := fun Z hZ => by
        have hj := (Finset.mem_filter.mp hZ).2; rw [h2sum Z hj, negMulLog_mul_pos h2pos (by positivity), hlog2, ← h2sum Z hj]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      · have hsymm : ∀ z : Fin n → Bool,
            negMulLog ((c z U + c (fl z j) U) / 2) = negMulLog ((c (fl z j) U + c z U) / 2) := fun z => by rw [add_comm]
        have havg_split : avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2)) =
            (2 : ℝ)⁻¹ ^ n * ∑ Z : Finset (Fin n), negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) := by
          unfold avg; congr 1; exact (Equiv.sum_comp fsetToBool _).symm
        rw [havg_split]
        have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z)
          (fun Z => negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2))).symm
        simp only [not_not] at hsp
        have hbij : ∑ Z with j ∈ Z, negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) =
            ∑ Z with j ∉ Z, negMulLog ((c (fsetToBool Z) U + c (fl (fsetToBool Z) j) U) / 2) := by
          rw [sum_filter_insert j]; refine Finset.sum_congr rfl fun Z hZ => ?_
          rw [fsetToBool_insert j Z (Finset.mem_filter.mp hZ).2, fl_fl, add_comm]
        rw [hsp, hbij]; ring
      · rw [← Finset.mul_sum, Finset.sum_add_distrib, ← sum_filter_insert j (pz U)]
        have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (pz U)
        simp only [not_not] at hsp; rw [hsp, hpz_sum_U]
    simp_rw [hpair_Z, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_avg : ∑ U : Finset (Fin n), avg (c · U) = 1 := by rw [← avg_sum]; simp_rw [hparseval_z]; exact avg_const 1
    rw [hsum_avg, mul_one, hHU_eq]
    have hS1j : ∑ U : Finset (Fin n), avg (fun z => negMulLog ((c z U + c (fl z j) U) / 2) - (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) =
        (∑ U, avg fun z => negMulLog ((c z U + c (fl z j) U) / 2)) - avg (fun z => ∑ U, negMulLog (c z U)) := by
      rw [avg_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun U _ => ?_
      rw [avg_sub]; congr 1
      have h1 : avg (fun z => (negMulLog (c z U) + negMulLog (c (fl z j) U)) / 2) =
          (1 / 2 : ℝ) * (avg (fun z => negMulLog (c z U)) + avg (fun z => negMulLog (c (fl z j) U))) := by
        rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
      rw [h1, avg_flip j (fun z => negMulLog (c z U))]; ring
    rw [hS1j]; ring
  have hhan_id : S1 - Ez = (HU - ∑ U, negMulLog (∑ Z, pz U Z)) - ∑ j : Fin n, (HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) := by
    rw [hHzU_eq]; simp_rw [hHzj_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [S1]; ring
  have hpart_bij : ∀ (U : Finset (Fin n)) (F : Finset (Fin n) → ℝ), ∑ Z : Finset (Fin n), F Z = ∑ W ∈ Uᶜ.powerset, ∑ T ∈ U.powerset, F (W ∪ T) := fun U F => by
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
  have hHZu_nn : 0 ≤ HZu := by
    dsimp [HZu, HU]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_nonneg fun U _ => ?_
    rw [hpart_bij U (fun Z => negMulLog (pz U Z)), ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun W _ => ?_
    linarith [negMulLog_sum_le U.powerset (fun T => pz U (W ∪ T)) (fun _ _ => by dsimp [pz]; positivity)]
  have hHZu_le : HZu ≤ S1 - Ez := by
    rw [hhan_id]
    have hrew_rhs : (HU - ∑ U, negMulLog (∑ Z, pz U Z)) - ∑ j : Fin n, (HU - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) =
        ∑ U : Finset (Fin n), (((∑ Z, negMulLog (pz U Z)) - negMulLog (∑ Z, pz U Z)) -
          ∑ j : Fin n, ((∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)))) := by
      dsimp [HU]
      have h1 : ∑ j : Fin n, ((∑ U, ∑ Z, negMulLog (pz U Z)) - ∑ U, ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) =
          ∑ U, ∑ j : Fin n, ((∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) := by
        simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_comm
      rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [hrew_rhs]; dsimp [HZu, HU]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun U _ => ?_
    -- For fixed U: show ∑ j, H_U(Z_j | Z_{-j}) ≤ (∑ W ∈ Uᶜ.powerset, L (q W)) - L (∑ Z, pz U Z)
    suffices hU_bound : ∑ j : Fin n, ((∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z))) ≤
        (∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T))) - negMulLog (∑ Z, pz U Z) by linarith
    let q : Finset (Fin n) → ℝ := fun W => if W ⊆ Uᶜ then ∑ T ∈ U.powerset, pz U (W ∪ T) else 0
    have hq_nn : ∀ W, 0 ≤ q W := fun W => by
      dsimp [q]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => by dsimp [pz]; positivity
      · exact le_rfl
    have hq_sum : ∑ W, q W = ∑ Z, pz U Z := by
      dsimp [q]; rw [← Finset.sum_filter, show Finset.univ.filter (fun W : Finset (Fin n) => W ⊆ Uᶜ) = Uᶜ.powerset by ext W; simp]
      exact (hpart_bij U (pz U)).symm
    have hq_L : ∑ W, negMulLog (q W) = ∑ W ∈ Uᶜ.powerset, negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T)) := by
      have hpt : ∀ W : Finset (Fin n), negMulLog (q W) = if W ∈ Uᶜ.powerset then negMulLog (∑ T ∈ U.powerset, pz U (W ∪ T)) else 0 := fun W => by
        dsimp [q]; by_cases h : W ⊆ Uᶜ <;> simp [h, Finset.mem_powerset, negMulLog]
      simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hhan_q := han_ineq_unnorm q hq_nn; dsimp only at hhan_q; rw [hq_sum, hq_L] at hhan_q; refine le_trans ?_ hhan_q
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hjU : j ∈ U
    · -- For j ∈ U, hyperplane support kills one of pz U Z or pz U (insert j Z)
      have hzero_j : (∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) = 0 := by
        have hsp : ∑ Z, negMulLog (pz U Z) = ∑ Z with j ∉ Z, (negMulLog (pz U Z) + negMulLog (pz U (insert j Z))) := by
          have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (fun Z => negMulLog (pz U Z))).symm
          simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib]
        rw [hsp, ← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun Z hZ => ?_
        have hjZ := (Finset.mem_filter.mp hZ).2; have hhyp1 := hU_hyperplane s U (fsetToBool Z)
        have hhyp2 := hU_hyperplane s U (fsetToBool (insert j Z)); rw [fsetToBool_insert j Z hjZ, chi_flip, if_pos hjU] at hhyp2
        have hchi_sq : chi U (fsetToBool Z) = 1 ∨ chi U (fsetToBool Z) = -1 := by
          have h1 : chi U (fsetToBool Z) ^ 2 = 1 := by unfold chi; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => sgn_sq _
          rcases sq_eq_one_iff.mp h1 with h | h <;> [exact Or.inl h; exact Or.inr h]
        rcases hchi_sq with h1 | h1
        · rw [h1] at hhyp2; have h0 : fh (fun x => s x * s (x ∆ fl (fsetToBool Z) j)) U = 0 := by linarith
          have hp0 : pz U (insert j Z) = 0 := by dsimp [pz, c]; rw [fsetToBool_insert j Z hjZ, h0]; ring
          rw [hp0, add_zero, negMulLog_zero]; ring
        · rw [h1] at hhyp1; have h0 : fh (fun x => s x * s (x ∆ fsetToBool Z)) U = 0 := by linarith
          have hp0 : pz U Z = 0 := by dsimp [pz, c]; rw [h0]; ring
          rw [hp0, zero_add, negMulLog_zero]; ring
      rw [hzero_j]
      have hsp : ∑ W, negMulLog (q W) = ∑ W with j ∉ W, (negMulLog (q W) + negMulLog (q (insert j W))) := by
        have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Finset (Fin n) => j ∉ W) (fun W => negMulLog (q W))).symm
        simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib]
      rw [← hq_L, hsp, ← Finset.sum_sub_distrib]; exact Finset.sum_nonneg fun W _ => by linarith [negMulLog_add_le (hq_nn W) (hq_nn (insert j W))]
    · -- For j ∉ U, conditioning on Z_U reduces conditional entropy via ent_pair_convex_unnorm
      have hjUc : j ∈ Uᶜ := Finset.mem_compl.mpr hjU
      have hsp_p : (∑ Z, negMulLog (pz U Z)) - ∑ Z with j ∉ Z, negMulLog (pz U Z + pz U (insert j Z)) =
          ∑ W ∈ (Uᶜ.erase j).powerset, ∑ T ∈ U.powerset,
            (negMulLog (pz U (W ∪ T)) + negMulLog (pz U (insert j (W ∪ T))) -
             negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T)))) := by
        have hsp : ∑ Z, negMulLog (pz U Z) = ∑ Z with j ∉ Z, (negMulLog (pz U Z) + negMulLog (pz U (insert j Z))) := by
          have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z : Finset (Fin n) => j ∉ Z) (fun Z => negMulLog (pz U Z))).symm
          simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib]
        rw [hsp, ← Finset.sum_sub_distrib, ← Finset.sum_product']
        refine Finset.sum_bij (fun Z _ => (Z \ U, Z ∩ U)) ?_ ?_ ?_ ?_
        · intro Z hZ; have hjZ := (Finset.mem_filter.mp hZ).2; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
          exact ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => hjZ (h ▸ (Finset.mem_sdiff.mp hi).1),
            Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2⟩, Finset.inter_subset_right⟩
        · intro Z1 _ Z2 _ heq; have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
          rw [← Finset.sdiff_union_inter Z1 U, ← Finset.sdiff_union_inter Z2 U, h1, h2]
        · intro p hp; rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
          refine ⟨p.1 ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩, ?_⟩
          · rcases Finset.mem_union.mp h with h1 | h2
            · exact (Finset.mem_erase.mp (hp.1 h1)).1 rfl
            · exact hjU (hp.2 h2)
          · ext i
            · simp only [Finset.mem_sdiff, Finset.mem_union]; constructor
              · rintro ⟨h1 | h2, hn⟩; exact h1; exact (hn (hp.2 h2)).elim
              · intro h1; exact ⟨Or.inl h1, Finset.mem_compl.mp (Finset.mem_erase.mp (hp.1 h1)).2⟩
            · simp only [Finset.mem_inter, Finset.mem_union]; constructor
              · rintro ⟨h1 | h2, hi⟩
                · exact (Finset.mem_compl.mp (Finset.mem_erase.mp (hp.1 h1)).2 hi).elim
                · exact h2
              · intro h2; exact ⟨Or.inr h2, hp.2 h2⟩
        · intro Z _; rw [Finset.sdiff_union_inter]
      have hsp_q : (∑ W, negMulLog (q W)) - ∑ W with j ∉ W, negMulLog (q W + q (insert j W)) =
          ∑ W ∈ (Uᶜ.erase j).powerset,
            (negMulLog (q W) + negMulLog (q (insert j W)) - negMulLog (q W + q (insert j W))) := by
        have hsp : ∑ W, negMulLog (q W) = ∑ W with j ∉ W, (negMulLog (q W) + negMulLog (q (insert j W))) := by
          have h := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun W : Finset (Fin n) => j ∉ W) (fun W => negMulLog (q W))).symm
          simp only [not_not] at h; rw [h, sum_filter_insert j, ← Finset.sum_add_distrib]
        rw [hsp, ← Finset.sum_sub_distrib]
        symm; refine Finset.sum_subset (fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjW =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hW hjW)).1 rfl⟩) fun W hW hnot => ?_
        have hjW := (Finset.mem_filter.mp hW).2
        have hnsub : ¬ W ⊆ Uᶜ := fun hsub => hnot (Finset.mem_powerset.mpr fun i hi =>
          Finset.mem_erase.mpr ⟨fun h => hjW (h ▸ hi), hsub hi⟩)
        have hnsub2 : ¬ insert j W ⊆ Uᶜ := fun hsub => hnsub (fun i hi => hsub (Finset.mem_insert_of_mem hi))
        simp [q, hnsub, hnsub2, negMulLog]
      rw [hsp_p, ← hq_L, hsp_q]; refine Finset.sum_le_sum fun W hW => ?_
      have hWsub : W ⊆ Uᶜ := fun i hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hW hi)).2
      have hWsub2 : insert j W ⊆ Uᶜ := Finset.insert_subset_iff.mpr ⟨hjUc, hWsub⟩; have hqW : q W = ∑ T ∈ U.powerset, pz U (W ∪ T) := by dsimp [q]; rw [if_pos hWsub]
      have hqWj : q (insert j W) = ∑ T ∈ U.powerset, pz U (insert j (W ∪ T)) := by
        dsimp [q]; rw [if_pos hWsub2]; exact Finset.sum_congr rfl fun T _ => by rw [Finset.insert_union]
      rw [hqW, hqWj]
      have hconv := ent_pair_convex_unnorm
        (fun T : Finset (Fin n) => if T ∈ U.powerset then (1 : ℝ) else 0)
        (fun T => pz U (W ∪ T)) (fun T => pz U (insert j (W ∪ T)))
        (fun T => by split_ifs <;> norm_num) (fun _ => by dsimp [pz]; positivity) (fun _ => by dsimp [pz]; positivity)
      have hA_eq : ∑ T : Finset (Fin n), (if T ∈ U.powerset then (1 : ℝ) else 0) * pz U (W ∪ T) = ∑ T ∈ U.powerset, pz U (W ∪ T) := by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hB_eq : ∑ T : Finset (Fin n), (if T ∈ U.powerset then (1 : ℝ) else 0) * pz U (insert j (W ∪ T)) = ∑ T ∈ U.powerset, pz U (insert j (W ∪ T)) := by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hR_eq : ∑ T : Finset (Fin n), (if T ∈ U.powerset then (1 : ℝ) else 0) *
            (negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T)) - negMulLog (pz U (insert j (W ∪ T)))) =
          ∑ T ∈ U.powerset, (negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T)) - negMulLog (pz U (insert j (W ∪ T)))) := by
        simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      dsimp only at hconv; rw [hA_eq, hB_eq, hR_eq] at hconv
      have hneg : ∑ T ∈ U.powerset, (negMulLog (pz U (W ∪ T)) + negMulLog (pz U (insert j (W ∪ T))) - negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T)))) =
          -(∑ T ∈ U.powerset, (negMulLog (pz U (W ∪ T) + pz U (insert j (W ∪ T))) -
            negMulLog (pz U (W ∪ T)) - negMulLog (pz U (insert j (W ∪ T))))) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun T _ => by ring
      linarith
  exact ⟨hhan_id, hHZu_nn, hHZu_le⟩

end OMA.FEIR38H1

open OMA.S_wpc_entropy_influence_conjecture in
/-- **Complete unconditional proof of `OMA.R_wpc_entropy_influence_conjecture_R38.H1`**. -/
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R38.H1 := by
  refine ⟨⟨OMA.FEIR38H1.ufn_strictConcaveOn, OMA.FEIR38H1.gphi_strictConcaveOn, OMA.FEIR38H1.vfn_strictConcaveOn, fun q hq =>
      ⟨fun hq12 => ⟨OMA.FEIR38H1.ufn_le_negMulLog hq.1 hq12, OMA.FEIR38H1.vfn_le_four_negMulLog hq.1 hq12⟩, OMA.FEIR38H1.Phifn_bounds hq.1 hq.2⟩⟩,
    fun n => ⟨fun f => ?_, fun a ha => OMA.FEIR38H1.thm3_op1_2a a ha⟩⟩
  have hpe_eq : ∀ i : Fin n,
      (∑ j : Fin n, (2 : ℝ)⁻¹ ^ n * ∑ x,
        (((sgn ∘ f) x - (sgn ∘ f) (Function.update x i (!(x i)))) ^ 2 / 4 -
         ((sgn ∘ f) (Function.update x j (!(x j))) -
          (sgn ∘ f) (Function.update (Function.update x j (!(x j))) i (!(Function.update x j (!(x j)) i)))) ^ 2 / 4) ^ 2 / 4) =
      OMA.FEIR38H1.dirE (OMA.FEIR38H1.pivInd f i) := fun i => by
    unfold OMA.FEIR38H1.dirE; refine Finset.sum_congr rfl fun j _ => ?_
    change OMA.FEIR38H1.avg _ = OMA.FEIR38H1.avg _; refine congrArg OMA.FEIR38H1.avg (funext fun x => ?_)
    rw [OMA.FEIR38H1.di_sq_eq_fl]; unfold OMA.FEIR38H1.fl; dsimp only [Function.comp_apply]; have h1 := OMA.FEIR38H1.pivInd_eq_sq f i x
    have h2 := OMA.FEIR38H1.pivInd_eq_sq f i (Function.update x j (!(x j))); unfold OMA.FEIR38H1.fl at h1 h2; rw [← h1, ← h2]; ring
  have hEp_eq : (∑ i : Fin n, ∑ j : Fin n, (2 : ℝ)⁻¹ ^ n * ∑ x,
        (((sgn ∘ f) x - (sgn ∘ f) (Function.update x i (!(x i)))) ^ 2 / 4 -
         ((sgn ∘ f) (Function.update x j (!(x j))) -
          (sgn ∘ f) (Function.update (Function.update x j (!(x j))) i (!(Function.update x j (!(x j)) i)))) ^ 2 / 4) ^ 2 / 4) =
      OMA.FEIR38H1.Epiv f := by
    unfold OMA.FEIR38H1.Epiv OMA.FEIR38H1.Iji
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change OMA.FEIR38H1.avg _ = OMA.FEIR38H1.avg _; refine congrArg OMA.FEIR38H1.avg (funext fun x => ?_)
    unfold OMA.FEIR38H1.fl; dsimp only [Function.comp_apply]; have h1 := OMA.FEIR38H1.pivInd_eq_sq f i x
    have h2 := OMA.FEIR38H1.pivInd_eq_sq f i (Function.update x j (!(x j))); unfold OMA.FEIR38H1.fl at h1 h2; rw [← h1, ← h2]; ring
  refine ⟨fun i => ?_, fun p hp => ?_, ?_, ?_, fun x y z hDT => ?_, fun l w x hw hw1 hDTk hIpos => ?_, ?_⟩
  · have hpw := OMA.FEIR38H1.pointwise_rf1_rf2 f i; dsimp only at hpw ⊢; rw [hpe_eq i]
    change 2 * (OMA.FEIR38H1.entF (sgn ∘ f) - ∑ Y with i ∉ Y, Real.negMulLog (OMA.FEIR38H1.fh (sgn ∘ f) Y ^ 2 + OMA.FEIR38H1.fh (sgn ∘ f) (insert i Y) ^ 2)) -
        (OMA.FEIR38H1.entF (sgn ∘ f) - (OMA.FEIR38H1.entF (fun x => (sgn ∘ f) (Function.update x i false)) + OMA.FEIR38H1.entF (fun x => (sgn ∘ f) (Function.update x i true))) / 2) ≤
        OMA.FEIR38H1.ufn (OMA.FEIR38H1.infC (sgn ∘ f) i) ∧
      OMA.FEIR38H1.ufn (OMA.FEIR38H1.infC (sgn ∘ f) i) ≤ 2 * Real.log 2 * OMA.FEIR38H1.dirE (OMA.FEIR38H1.pivInd f i) ∧
      OMA.FEIR38H1.entF (sgn ∘ f) - (OMA.FEIR38H1.entF (fun x => (sgn ∘ f) (Function.update x i false)) + OMA.FEIR38H1.entF (fun x => (sgn ∘ f) (Function.update x i true))) / 2 ≤
        OMA.FEIR38H1.vfn (OMA.FEIR38H1.infC (sgn ∘ f) i) ∧
      OMA.FEIR38H1.vfn (OMA.FEIR38H1.infC (sgn ∘ f) i) ≤ 4 * (2 * Real.log 2) * OMA.FEIR38H1.dirE (OMA.FEIR38H1.pivInd f i)
    refine ⟨by linarith [hpw.1], hpw.2.1, by linarith [hpw.2.2.1], by linarith [hpw.2.2.2]⟩
  · have hup := OMA.FEIR38H1.restrHp_upper_rf2 f hp; dsimp only at hup ⊢
    rw [hEp_eq]; change OMA.FEIR38H1.restrHp f p ≤ 2 * (2 * Real.log 2) * p ^ 2 * OMA.FEIR38H1.Epiv f; linarith
  · have hgl := (OMA.FEIR38H1.thm1_rf2_global f).1; dsimp only at hgl ⊢
    rw [hEp_eq]; change OMA.FEIR38H1.entF (sgn ∘ f) ≤ 2 * (2 * Real.log 2) * OMA.FEIR38H1.Epiv f; linarith
  · intro hIpos hEp; have hgl := (OMA.FEIR38H1.thm1_rf2_global f).2 hIpos; dsimp only at hgl hEp ⊢; rw [hEp_eq] at hEp ⊢; exact hgl hEp
  · have hcore := OMA.FEIR38H1.dt_ind_core f x y z hDT; refine ⟨hcore.1, hcore.2.1, fun hIpos => OMA.FEIR38H1.dt_bd_of_Vpersp hIpos hcore.2.2.2.1 hcore.2.2.2.2⟩
  · have hcore_k : ∀ k : Fin l, (∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j) ≤ x k ∧
        OMA.FEIR38H1.entF (sgn ∘ f) ≤ OMA.FEIR38H1.Vpersp (x k) (∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j) := fun k => by
      obtain ⟨y, z, hDT⟩ := hDTk k; have hc := OMA.FEIR38H1.dt_ind_core f (x k) y z hDT; exact ⟨hc.2.2.2.1, hc.2.2.2.2⟩
    have hpersp := OMA.FEIR38H1.Vpersp_concave_sum Finset.univ w x (fun _ => ∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j)
      (fun k _ => hw k) (fun _ _ => hIpos.le) (fun k _ => (hcore_k k).1)
    rw [← Finset.sum_mul, hw1, one_mul] at hpersp
    have hH_le : OMA.FEIR38H1.entF (sgn ∘ f) ≤ OMA.FEIR38H1.Vpersp (∑ k, w k * x k) (∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j) := by
      calc OMA.FEIR38H1.entF (sgn ∘ f)
          = (∑ k, w k) * OMA.FEIR38H1.entF (sgn ∘ f) := by rw [hw1, one_mul]
        _ = ∑ k, w k * OMA.FEIR38H1.entF (sgn ∘ f) := Finset.sum_mul _ _ _
        _ ≤ ∑ k, w k * OMA.FEIR38H1.Vpersp (x k) (∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcore_k k).2 (hw k)
        _ ≤ _ := hpersp
    have hI_le_Dm : ∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j ≤ ∑ k, w k * x k := by
      calc ∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j
          = ∑ k, w k * (∑ j : Fin n, OMA.FEIR38H1.infC (sgn ∘ f) j) := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ k, w k * x k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcore_k k).1 (hw k)
    exact OMA.FEIR38H1.dt_bd_of_Vpersp hIpos hI_le_Dm hH_le
  · exact OMA.FEIR38H1.thm4_op1_2b f
