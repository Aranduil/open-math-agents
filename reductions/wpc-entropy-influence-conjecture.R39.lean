-- Credit: @asystemoffields
import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Phase-68 Even-Parity Subcube OP1 Magic-Cancellation (`OP1-3A/3B`), Universal Tsallis-$k$ Hilbertian Abelian Metrics (`P68-2A`), Purely Analytic $H_{\Omega_2}'(1) \le 2 H_{\Omega_2}(1)$ & Universal $p_0'(1) \le 2 p_0(1)$ (`P68-2B`), & Variance-Weighted Fourier-Sparsity / 2-Parity / Block-Residual FEI (`P68-1A/2A/2B`) (`R39`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the
complementary high-Fourier-sparsity regime `H2` (`Var(f) · log(s_Four(f) - 1) > I(f)`),
using `H1`'s four unconditional Phase-68 breakthroughs proved in `R39.H1` (all via pure
finite sums and elementary calculus, with zero `MeasureTheory`, zero integrals, and zero
interval arithmetic):

* `H1` (**Phase-68 `OP1-3A/3B`, `P68-2A`, `P68-2B`, & `P68-1A/2A(3)/2B(3)` Package**,
  proved unconditionally in `R39.H1`):
  1. **Even-Parity Subcube Magic-Cancellation OP1 Closure (`OP1-3A` & `OP1-3B`)**:
     for every real `a : (Fin n → Bool) → ℝ` with `E[a^2] = 1`,
     `E_z(a) ≤ B_ZU(a) ≤ (1 - ‖p‖_2^2) log 2 + 2 V(a) I(a) ≤ (2 log 2) V(a) (1 - V(a)/2) + 2 V(a) I(a)`;
     for every Boolean `f` with bias `p_1 := min(Pr[f=true], Pr[f=false]) ≤ 1/10`,
     exact Open Problem 1 `E_z(f) ≤ B_ZU(f) ≤ (2 log 2) I(f)`;
     and whenever `∀ j, I_j(a) = |â({j})|` (all monotone, unate, and LTF Boolean functions),
     `E_z(a) ≤ S_1(a) ≤ (2 log 2) I(a) + (2 - 2 log 2) W_1(a) ≤ (2 log 2) I(a) + (2 - 2 log 2)`.
  2. **Universal Tsallis-$k$ Hilbertian Metric on Every Finite Abelian Group `G` (`P68-2A`)**:
     for every finite abelian group `G` and every integer `k ≥ 2`, exact additive-energy identity
     `T_k(e^{iφ}) = (2 / (k - 1)) E_{M_k(G)}[sin^2(Δ_k(φ) / 2)]`, constant-zero `m`-power
     `T_k(f^m) ≤ m^2 T_k(f)` (`∀ m : ℤ`), Hilbertian triangle inequality
     `√(T_k(f · g)) ≤ √(T_k(f)) + √(T_k(g))`, sub-parallelogram
     `T_k(f · g) + T_k(f · ḡ) ≤ 2 T_k(f) + 2 T_k(g)`, and universal semicircle phase-flow
     monotonicity `T_2'(1) ≤ 2 T_2(1)` for all `φ : G → [0, π]`.
  3. **Purely Analytic Universal `p_0'(1) ≤ 2 p_0(1)` & Complete `H_{Ω_2}'(1) ≤ 2 H_{Ω_2}(1)` (`P68-2B`)**:
     for every finite abelian group `G` and `φ : G → [0, π]`, `p_0'(1) ≤ 2 p_0(1)`; and for
     every `φ : (Fin 2 → Bool) → [0, π]`, `deriv (fun t => H_{Ω_2}(e^{itφ})) 1 ≤ 2 H_{Ω_2}(e^{iφ})`
     proved 100% analytically without interval arithmetic.
  4. **Sharp Variance-Entropy, Variance-Weighted Fourier-Sparsity FEI, 2-Variable Parity
     Influence Identity, & Exact Block-Residual Identities (`P68-2B(3)`, `P68-2A(3)`, `P68-1A`)**:
     for every Boolean `f`, `h_2(Var(f)) ≤ (2 log 2) I(f)` and
     `H_full(f) ≤ Var(f) log(s_Four(f) - 1) + (2 log 2) I(f)`;
     for every real `a` and `i ≠ j`, `I(a) - (I(a|_{x_i = x_j}) + I(a|_{x_i = -x_j})) / 2 = 2 I_{i,j}(a)`;
     and for every unit-`L^2` real `a` and subset `A`, exact block-residual identities
     `ρ_A(a) = H_full(a) + E_{x_A}[H_full(a_{x_A})] - 2 H(W_{Aᶜ}) ≥ 0` and
     `ρ_A(a) + ρ_{Aᶜ}(a) = E_{x_A}[H_full(a_{x_A})] + E_{x_{Aᶜ}}[H_full(a_{x_{Aᶜ}})] - 2 I(W_A; W_{Aᶜ})`.
* `H2` (**Complementary High-Fourier-Sparsity Regime**):
  there exists a universal constant `C` such that every Boolean `f : (Fin n → Bool) → Bool`
  satisfying `(1 - fourier f ∅ ^ 2) * log ((#{S | fourier f S ≠ 0} : ℝ) - 1) > totalInfluence f`
  obeys `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), set `K := max ((1 + 2 * log 2) / log 2) C`. For any
Boolean `f : (Fin n → Bool) → Bool`:
- If `(1 - fourier f ∅ ^ 2) * log ((#{S | fourier f S ≠ 0} : ℝ) - 1) ≤ totalInfluence f`,
  `H1`'s Variance-Weighted Fourier-Sparsity FEI yields
  `H_full(f) ≤ (1 + 2 * log 2) * totalInfluence f`, hence
  `spectralEntropy f ≤ ((1 + 2 * log 2) / log 2) * totalInfluence f ≤ K * totalInfluence f`.
- Otherwise `H2` applies directly, giving `spectralEntropy f ≤ C * totalInfluence f ≤ K * totalInfluence f`.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R39

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped symmDiff

/-- **Hypothesis 1 (Phase-68 `OP1-3A/3B`, Universal Tsallis-$k$ Metric `P68-2A`, Purely Analytic
`p_0` & `H_{Ω_2}` Phase-Flow `P68-2B`, and Variance-Sparsity / 2-Parity / Block-Residual Package,
proved unconditionally in `R39.H1`)**. -/
def H1 : Prop :=
let L:=negMulLog;let h q:=L q+L (1-q);let t:=2*log 2;let X(x:ℝ):=(Complex.I*x).exp
let d x y:=L ((x+y)/2)-(L x+L y)/2
(∀ n,let B:=Fin n→Bool;let F:=Finset (Fin n);let R:=B→ℝ;let r:ℝ:=2⁻¹^n;let P(K:F):=K.powerset
let A(a:R):=r*∑ x,a x;let C a S:=A fun x=>a x*∏ i∈S,sgn (x i);let H a:=∑ S,L (C a S^2)
let J a i:=∑ S with i∈S,C a S^2;let I a:=∑ i,J a i;let V a:=1-C a ∅^2
let c a z U:=C (fun x=>a x*a (x∆z)) U^2;let Z a:=(∑ U,L (A (c a · U)))-A (H∘fun z x=>a x*a (x∆z))
let S a:=∑ j,∑ U,A fun z=>d (c a z U) (c a (update z j !(z j)) U);let e a w Y:=r*c a (fun i=>decide (i∈Y)) w
let Q a:=S a-((∑ w,∑ Y,L (e a w Y))-∑ w,∑ K∈P wᶜ,L (∑ Y∈P w,e a w (K∪Y)))
let M a K:=∑ T∈P K,L (∑ U∈P Kᶜ,C a (U∪T)^2);let b a K:=A fun z=>H fun x=>a fun i=>if i∈K then z i else x i
let ρ a K:=(H a-M a Kᶜ)-(M a Kᶜ-b a K)
(∀ a:R,A (a^2)=1→let v:=V a;let q:=(1-∑ U,C a U^4)*log 2+2*v*I a;let l:=t*I a
Z a≤Q a∧Q a≤S a∧Q a≤q∧q≤t*v*(1-v/2)+2*v*I a∧
((∀ j,J a j=|C a {j}|)→S a≤l+(2-t)*∑ j,C a {j}^2∧S a≤l+2-t)∧
∀ K,ρ a K=H a+b a K-2*M a Kᶜ∧0≤ρ a K∧ρ a K+ρ a Kᶜ=b a K+b a Kᶜ-2*(M a K+M a Kᶜ-H a))∧
(∀ f:B→Bool,let s:=sgn∘f
((1-|C s ∅|)/2≤1/10→Q s≤t*I s)∧h (V s)≤t*I s∧H s≤V s*log ((#{U|C s U≠0}:ℝ)-1)+t*I s)∧
∀ (a:R)(i j:Fin n),i≠j→I a-(I (fun x=>a (update x i (x j)))+I (fun x=>a (update x i !(x j))))/2=2*∑ U with i∈U∧j∈U,C a U^2)∧
(∀ (G:Type)[AddCommGroup G][Fintype G][DecidableEq G],let N:=(Fintype.card G:ℝ);let D:=AddChar G ℂ
let f g (ψ:D):=(N:ℂ)⁻¹*∑ x,g x*star (ψ x);let T (k:ℕ) g:=(1-∑ ψ:D,‖f g ψ‖^(2*k))/((k:ℝ)-1)
(∀ k≥2,∀ φ ψ:G→ℝ,let v:=X∘φ;let w:=X∘ψ;let q:=T k;let K:=Fin k→G
q v=2/((k:ℝ)-1)*(N⁻¹^(2*k-1)*∑ x:K,∑ y:K with ∑ i,x i=∑ i,y i,sin ((∑ i,(φ (x i)-φ (y i)))/2)^2)∧
(∀ m:ℤ,q (v^m)≤↑m^2*q v)∧√(q (v*w))≤√(q v)+√(q w)∧q (v*w)+q (v*star w)≤2*q v+2*q w)∧
∀ φ:G→ℝ,(∀ x,0≤φ x∧φ x≤π)→let g s x:=X (s*φ x)
deriv (T 2∘g) 1≤2*T 2 (g 1)∧deriv (fun s=>‖f (g s) 0‖^2) 1≤2*‖f (g 1) 0‖^2)∧
∀ φ:(Fin 2→Bool)→ℝ,(∀ x,0≤φ x∧φ x≤π)→
let W s:=∑ U:Finset (Fin 2),L (‖(4:ℂ)⁻¹*∑ x,X (s*φ x)*↑(∏ i∈U,sgn (x i))‖^2)
deriv W 1≤2*W 1

/-- **Hypothesis 2 (Complementary High-Fourier-Sparsity Regime)**:
there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
with `(1 - fourier f ∅ ^ 2) * log ((#{S | fourier f S ≠ 0} : ℝ) - 1) > totalInfluence f` obeys
`spectralEntropy f ≤ C * totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    totalInfluence f <
      (1 - fourier f ∅ ^ 2) * log ((#(univ.filter fun S : Finset (Fin n) => fourier f S ≠ 0) : ℝ) - 1) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨max ((1 + 2 * log 2) / log 2) C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  have hC_eq : ∀ S : Finset (Fin n),
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (sgn ∘ f) x * ∏ i ∈ S, sgn (x i) = fourier f S := fun S => by
    simp only [S_wpc_entropy_influence_conjecture.fourier, Function.comp_apply, one_div, inv_pow]
  have hI_eq : (∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S,
      ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (sgn ∘ f) x * ∏ j ∈ S, sgn (x j)) ^ 2) =
      totalInfluence f := by
    simp_rw [hC_eq, Finset.sum_filter]; rw [Finset.sum_comm]; unfold totalInfluence
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
  by_cases hsp : totalInfluence f <
      (1 - fourier f ∅ ^ 2) * log ((#(univ.filter fun S : Finset (Fin n) => fourier f S ≠ 0) : ℝ) - 1)
  · exact (hC n f hsp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI_nn)
  · push Not at hsp
    have h4 := ((h1.1 n).2.1 f).2.2
    dsimp only at h4
    rw [hI_eq] at h4
    simp_rw [hC_eq] at h4
    have hH_le : (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) ≤
        (1 + 2 * log 2) * totalInfluence f := by linarith
    rw [hspec_eq]
    calc (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2
        ≤ ((1 + 2 * log 2) * totalInfluence f) / log 2 := div_le_div_of_nonneg_right hH_le hlog2.le
      _ = ((1 + 2 * log 2) / log 2) * totalInfluence f := by ring
      _ ≤ max ((1 + 2 * log 2) / log 2) C * totalInfluence f :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hI_nn

end OMA.R_wpc_entropy_influence_conjecture_R39
