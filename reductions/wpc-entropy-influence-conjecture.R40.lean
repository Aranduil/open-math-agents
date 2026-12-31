-- Credit: @asystemoffields
import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Phase-69 Zero-Box Analytic $|G| = 4$ & Universal 2-Valued Full-Circle Squaring (`P69-2A/2C/2D`), Global $\psi$-Concavity & Boolean Pointwise Inner-Product Law $\mathcal{B}_{\mathrm{spade}}$ (`OP1-4A/4B`), Sharp 2-Parity $\phi_1$-Potential Drop (`P69-A1a`), & Universal Degree-Entropy / $\ln n$ Cancellation (`P69-A2b`, `P69-1B(2)`) (`R40`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the
complementary high conditional-given-degree entropy regime `H2`
(`totalInfluence f < H_full(f) - H(|W|)`), using `H1`'s four unconditional Phase-69
breakthroughs proved in `R40.H1` (100% purely analytic / finite-sum, with zero
`MeasureTheory`, zero integrals, and zero interval arithmetic):

* `H1` (**Phase-69 Analytic Abelian Squaring & Mixtures `P69-2A/2C/2D`, `OP1-4A/4B`,
  2-Parity $\phi_1$-Potential `P69-A1a`, & Degree-Entropy / $\ln n$ Cancellation
  `P69-A2b` / `P69-1B(2)` Package**, proved unconditionally in `R40.H1`):
  1. **Zero-Box Analytic Closure of ALL $|G| = 4$ Groups ($\mathbb{Z}_4$ & $\Omega_2$) +
     Universal 2-Valued Full-Circle Squaring on EVERY Finite Abelian Group `G` +
     Arbitrary-Weight $\Omega_2$ Spectral Mixtures & All 2-Bit Marginals (`P69-2A`, `P69-2C`, `P69-2D`)**:
     - For every finite abelian group `G`: full-circle squaring $H_G(u^2) \le 4 H_G(u)$
       for every unit-modulus 2-valued $u : G \to \{a, b\} \subset S^1$ (`P69-2C`) AND for
       every unit-modulus $u : G \to S^1$ when $|G| = 4$ (`P69-2A(2)`, covering BOTH
       $\mathbb{Z}_4$ and $\Omega_2$!), plus purely analytic semicircle phase-flow
       $\frac{d}{dt}\big|_{t=1} H_G(e^{it\phi}) \le 2 H_G(e^{i\phi})$ for every $|G| = 4$
       and $\phi : G \to [0, \pi]$ (`P69-2A(1)`).
     - For every finite convex mixture $\bar p(t) = \sum_r w_r p_{\Omega_2}(\phi_r)(t)$
       ($\phi_r : \Omega_2 \to [0, \pi]$), $2 H(\bar p)(1) - H(\bar p)'(1) \ge
       2(1 - e^{-1})(1 - \max_U \bar p(1, U)) \ge 0$, and consequently for every $n \ge 2$,
       $\phi : \Omega_n \to [0, \pi]$, and $i \neq j$, $H(W_{\{i,j\}})'(1) \le 2 H(W_{\{i,j\}})(1)$.
  2. **Exact Degree-Gap Identity, Global $\psi$-Concavity Master Bound, & Exact Real-Boolean
     Pointwise Inner-Product Law $(\heartsuit)$ / $\mathcal{B}_{\mathrm{spade}}$ (`OP1-4A`, `OP1-4B`)**:
     - For every unit-$L^2$ real $a : \Omega_n \to \mathbb{R}$: exact identities
       $M_{\mathrm{in}} = 2I - 2S - u$ and $2 D_{\mathrm{in}} = 2I - 2S - \mathcal{D}_{\mathrm{deg}}$,
       universal degree-$\le d$ floor $\mathcal{D}_{\mathrm{deg}} \ge 2 W_{\le d}(I - 3d)$,
       and global $\psi$-concavity master bound
       $u\log 2 + \mathrm{uP} \le u\log 2 + M_{\mathrm{in}}\psi(2\sqrt{\bar r(1-\bar r)})$.
     - For every Boolean $a : \Omega_n \to \{\pm 1\}$ ($a(x)^2 = 1$), every coordinate $j$,
       and every $z$: exact pointwise law $\sum_{U \not\ni j} h_U(z) h_U(z \oplus e_j) = 1 - 2 I_j(a)$
       and $\sum_{U \not\ni j} h_U(z)^2 = P_j(z) = 1 - 2 I_j(a) + 2\mathrm{Stab}_z(\mathbf{1}_{E_j})$,
       and coordinatewise Pivotal-Stability Ceiling
       $\mathcal{B}_{\mathrm{out}, j}(a) \le \mathcal{B}_{\mathrm{spade}, j}(a) \le \Phi_{\mathrm{out}}(I_j(a))$.
  3. **Exact 2-Parity Merged-Influence, Coset Entropy Drop, & Sharp $\phi_1$-Potential Drop (`P69-A1a`)**:
     for every unit-$L^2$ real $a$ and $i \neq j$,
     $\mathbb{E}_s[I_j(a|_{x_i = s x_j})] = I_i(a) + I_j(a) - 2 I_{\{i,j\}}(a)$,
     $H_{\mathrm{full}}(a) - \mathbb{E}_s[H_{\mathrm{full}}(a|_{x_i = s x_j})] \le v(I_{i\oplus j}^{\mathrm{fold}}(a))$,
     and $I_{i\oplus j}^{\mathrm{fold}}(a) \le \min(I_i(a), I_j(a)) \le \Phi_{\mathrm{2P}}(a) - \mathbb{E}_s[\Phi_{\mathrm{2P}}(a|_{x_i = s x_j})]$.
  4. **Universal Degree-Entropy Lemma & Exact Discrete $\ln n$ Cancellation Identity
     (`P69-A2b`, `P69-1B(2)`)**:
     for every Boolean $a : \Omega_n \to \{\pm 1\}$, $H(|W|) \le (1 + 2\log 2) I(a)$; and for
     every real $\phi : \Omega_n \to \mathbb{R}$,
     $\frac{2}{3}\langle L\phi, \phi^3\rangle - \frac{1}{2}\langle L(\phi^2), \phi^2\rangle = \frac{2}{3}\sum_i \mathbb{E}[(D_i\phi)^4]$
     (stated cleanly in cleared-denominator form $8\langle 2L\phi, \phi^3\rangle - 6\langle 2L(\phi^2), \phi^2\rangle = \sum_i \mathbb{E}[(\phi(x)-\phi(x^{\oplus i}))^4]$).
* `H2` (**Complementary High Conditional-Given-Degree Entropy Regime**):
  there exists a universal constant `C` such that every Boolean `f : (Fin n → Bool) → Bool`
  satisfying `totalInfluence f < H_full(f) - H(|W|)` obeys
  `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), set `K := max ((2 + 2 * log 2) / log 2) C`. For any
Boolean `f : (Fin n → Bool) → Bool`:
- If `H_full(f) - H(|W|) ≤ totalInfluence f`, `H1`'s Universal Degree-Entropy Lemma applied to
  `sgn ∘ f` yields `H(|W|) ≤ (1 + 2 * log 2) * totalInfluence f`, hence
  `H_full(f) ≤ (2 + 2 * log 2) * totalInfluence f` and
  `spectralEntropy f ≤ ((2 + 2 * log 2) / log 2) * totalInfluence f ≤ K * totalInfluence f`.
- Otherwise `H2` applies directly, giving `spectralEntropy f ≤ C * totalInfluence f ≤ K * totalInfluence f`.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R40

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open Complex (I)
open Fintype (card)
open scoped symmDiff

/-- **Hypothesis 1 (Phase-69 Zero-Box Analytic $|G| = 4$ & 2-Valued Abelian Squaring,
$\Omega_2$ Mixtures & 2-Bit Marginals, `OP1-4A/4B`, 2-Parity $\phi_1$-Potential,
and Universal Degree-Entropy / $\ln n$ Cancellation Package, proved unconditionally in `R40.H1`)**. -/
def H1 : Prop :=
let L:=negMulLog;let ψ s:=-(L (1+s)+L (1-s))/2;let g q:=ψ (2*√(q-q^2));let X(x:ℝ):=(I*x).exp;let B n:=Fin n→Bool
let F{n} s (φ:B n→ℝ)S:=‖2⁻¹^n*∑ x,X (s*φ x)*↑(∏ i∈S,sgn (x i))‖^2;let I0{α}(φ:α→ℝ):=∀ x,0≤φ x∧φ x≤π
(∀(G:Type)[AddCommGroup G][Fintype G],let Q(u:G→ℂ):=∑ χ:AddChar G ℂ,L (‖(card G:ℂ)⁻¹*∑ x,u x*star (χ x)‖^2)
(∀ u,(∀ x,‖u x‖=1)→(∃ a b,∀ x,u x=a∨u x=b)∨card G=4→Q (u^2)≤4*Q u)∧(card G=4→∀ φ,I0 φ→deriv (fun s:ℝ=>Q (X∘(s•φ))) 1≤2*Q (X∘φ)))∧
(∀ m (w:Fin m→ℝ)(φ:_→B 2→ℝ),0≤w→∑ r,w r=1→(∀ r,I0 (φ r))→let p s U:=∑ r,w r*F s (φ r) U;let H s:=∑ U,L (p s U)
(2-2*exp (-1))*(1-univ.sup' (by simp) (p 1))≤2*H 1-deriv H 1)∧
∀ n,let R:=B n→ℝ;let k x i:=update x i !(x i);let A(a:R):=2⁻¹^n*∑ x,a x;let C a S:=A fun x=>a x*∏ i∈S,sgn (x i)
let H a:=∑ S,L (C a S^2);let J a i:=∑ S with i∈S,C a S^2;let W a:=∑ i,J a i;let Φ a:=W a+∑ i,L (J a i)/2/log 2
(∀ φ:R,(let N(u:R)x:=∑ i,(u x-u (k x i));A (8*N φ*φ^3-6*N (φ^2)*φ^2)=∑ i,A fun x=>(φ x-φ (k x i))^4)∧
∀ i j,i≠j→I0 φ→let V s:=∑ a:Bool,∑ b:Bool,L (∑ S with (i∈S↔a)∧(j∈S↔b),F s φ S);deriv V 1≤2*V 1)∧
∀ a:R,A (a^2)=1→let p S:=C a S^2;let h z U:=C (fun x=>a x*a (x∆z)) U;let c z U:=h z U^2;let T:=2*(W a-∑ j,J a j^2)
let u:=1-∑ S,p S^2;let w U V:=p U*p V/#(U∆V);let M:=∑ U with 2≤#U,A (c · U)*(#U-1)
let D:=∑ U,∑ V,2*#(U\V)*#(V\U)*w U V;let E:=∑ U,∑ V,((#U:ℝ)-#V)^2*w U V
M=T-u∧2*D=T-E∧(∀ m,2*(W a-3*m)*(∑ U with m≥#U,p U)≤E)∧
∑ U,A (fun w=>L (A fun y=>c (fun i=>if i∈U then y i else w i) U)-L (c w U))≤u*log 2+M*g (D/M)∧
((∀ x,a x^2=1)→∑ m∈Iic n,L (∑ U with m=#U,p U)≤(1+2*log 2)*W a∧
∀ j,let t:=1-2*J a j;let E x:=a x*a (k x j);let P z:=(1+A fun x=>E x*E (x∆z))/2;let f P:=P*ψ √(1-(t/P)^2)
∑ U with j∉U,A (fun z=>L ((c z U+c (k z j) U)/2)-L (c z U))≤A (f∘P)∧A (f∘P)≤f ((1+t^2)/2)∧
∀ z,∑ U with j∉U,h z U*h (k z j) U=t∧P z=∑ U with j∉U,c z U)∧
∀ i j,i≠j→let t b x:=a (update x i (x j^^b));let Y:=∑ U with i∉U,p U⊓p (U∆{i,j});let v:=J a i⊓J a j
∑ b,J (t b) j/2=J a i+J a j-2*(∑ U with i∈U∧j∈U,p U)∧H a-∑ b,H (t b)/2≤L Y+L (1-Y)+g Y∧Y≤v∧v≤Φ a-∑ b,Φ (t b)/2

/-- **Hypothesis 2 (Complementary High Conditional-Given-Degree Entropy Regime)**:
there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
whose conditional spectral entropy given degree `H_full(f) - H(|W|)` strictly exceeds
`totalInfluence f` obeys `spectralEntropy f ≤ C * totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    totalInfluence f <
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) -
        ∑ m ∈ Iic n, negMulLog (∑ S : Finset (Fin n) with m = S.card, fourier f S ^ 2) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨max ((2 + 2 * log 2) / log 2) C, fun n f => ?_⟩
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
  by_cases hcond : totalInfluence f <
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) -
        ∑ m ∈ Iic n, negMulLog (∑ S : Finset (Fin n) with m = S.card, fourier f S ^ 2)
  · exact (hC n f hcond).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI_nn)
  · push Not at hcond
    have hsq : ∀ x : Fin n → Bool, (sgn ∘ f) x ^ 2 = 1 := fun x => by
      simp only [Function.comp_apply]; cases f x <;> norm_num [sgn]
    have ha1 : (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, ((sgn ∘ f) ^ 2) x = 1 := by
      simp only [Pi.pow_apply, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        inv_pow]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp
    have hdeg := (((h1.2.2 n).2 (sgn ∘ f) ha1).2.2.2.2.1 hsq).1
    dsimp only at hdeg
    rw [hI_eq] at hdeg
    simp_rw [hC_eq] at hdeg
    have hH_le : (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) ≤
        (2 + 2 * log 2) * totalInfluence f := by linarith
    rw [hspec_eq]
    calc (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2
        ≤ ((2 + 2 * log 2) * totalInfluence f) / log 2 := div_le_div_of_nonneg_right hH_le hlog2.le
      _ = ((2 + 2 * log 2) / log 2) * totalInfluence f := by ring
      _ ≤ max ((2 + 2 * log 2) / log 2) C * totalInfluence f :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hI_nn

end OMA.R_wpc_entropy_influence_conjecture_R40
