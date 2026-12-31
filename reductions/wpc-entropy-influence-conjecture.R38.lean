-- Credit: @asystemoffields
import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Phase-67 Exact 1-Bit Concavity Engine (`u`, `ψ∘s`, `v`), Zero-Constant `E_piv` Bounds (`RF-1/2`), Adaptive Randomized Decision-Tree FEI (`RF-3/4`), Real-Sharp `OP1-2A` & Tensor-Additive Hyperplane Bound `B_ZU` (`OP1-2B`) (`R38`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture to the
complementary high-pivotal-energy (`E_piv(f) > (1 / (2 log 2)) · I(f)`) and high-average-query
(`RDT_0(f) > e · I(f)`) regime `H2`, using `H1`'s four unified Phase-67 breakthroughs proved
unconditionally in `R38.H1` (all driven by the single 1-bit concavity engine `u`, `ψ(2√(q(1-q)))`,
`v`, with zero `MeasureTheory` and zero integrals):

* `H1` (**Phase-67 1-Bit Concavity, `RF-1/2`, `RF-3/4`, `OP1-2A`, & `OP1-2B` Package**, proved
  unconditionally in `R38.H1`):
  1. **Exact 1-Bit Strict Concavity & Analytic Inequalities (`RF-1` / `RF-2` / `OP1-2A`)**:
     strict concavity on `[0, 1]` of `u(q) = h_2(q) - 2q(1-q)`, `g(q) = ψ(2√(q(1-q)))`, and
     `v(q) = h_2(q) + ψ(2√(q(1-q)))`; on `[0, 1/2]`, `u(m) ≤ m log(1/m)` and
     `v(m) ≤ 4 m log(1/m)`; and for `Φ_exact(q) := (2 log 2) q(1-q) + (q^2+(1-q)^2) ψ(2q(1-q)/(q^2+(1-q)^2))`,
     `Φ_exact(q) ≤ (2 log 2) q` for `q ∈ [1/2, 1]` and
     `Φ_exact(q) ≤ (2 log 2) q + (2 - 2 log 2) q^2` on `[0, 1]`.
  2. **Zero-Additive-Constant `E_piv` Bounds & `R31 Thm 2` Sharpening (`RF-1` & `RF-2`)**:
     for every Boolean `f : (Fin n → Bool) → Bool` and coordinate `i`,
     `ρ_i(f) ≤ u(I_i(f)) ≤ (2 log 2) I(1_{E_i(f)})`,
     `H_{cond,i}(f) + E_i(f) ≤ v(I_i(f)) ≤ (8 log 2) I(1_{E_i(f)})`,
     random-restriction polynomial bound `p κ_f(p) I(f) ≤ (4 log 2) p^2 E_piv(f)` for `p ∈ [0, 1]`,
     global zero-constant bound `H_full(f) ≤ (4 log 2) E_piv(f)`, and logarithmic sharpening
     `E_piv(f) ≥ I(f)/(2 log 2) → H_full(f) ≤ (2 log(E_piv(f)/I(f)) + 2 + 2 log(2 log 2)) I(f)`.
  3. **Adaptive Decision-Tree Peeling & Randomized Zero-Error Query Complexity FEI (`RF-3` & `RF-4`)**:
     exact adaptive peeling identities `H_full(f) = ∑_{v} 2^{-depth(v)} (H_{cond,i(v)}(f_v) + E_{i(v)}(f_v))`
     and `I(f) = ∑_{v} 2^{-depth(v)} I_{i(v)}(f_v)`, deterministic average-query FEI
     `H_full(f) ≤ D · v(I(f)/D) ≤ (log(D/I(f)) + 3) I(f)`, and via joint perspective concavity
     of `(D, I) ↦ D · v(I/D)` the immediate lift to ANY finite randomized zero-error decision
     tree distribution `{(w_k, T_k)}` computing `f`.
  4. **Exact Real-Sharp `OP1-2A` & `[1/2, 1]` / Record-Breaker Closures**:
     for every real `a : (Fin n → Bool) → ℝ` with `E[a^2] = 1`,
     `E_z(a) ≤ S_1(a) ≤ ∑_j Φ_exact(I_j(a))`, exact Open Problem 1 `S_1(a) ≤ (2 log 2) I(a)`
     whenever `∀ j, I_j(a) ∈ {0} ∪ [1/2, 1]`, quadratic excess bound
     `S_1(a) ≤ (2 log 2) I(a) + (2 - 2 log 2) ∑_{I_j < 1/2} I_j(a)^2`, and
     `S_1(a) ≤ (2 log 2 + (2 - 2 log 2) M) I(a)` whenever `∀ j, I_j(a) ≤ M`.
  5. **Exact Han-Deficit Identity & Tensor-Additive Hyperplane Bound `B_ZU` (`OP1-2B`)**:
     for every Boolean `f` with joint law `P(U, Z) = 2^{-n} h_U(Z)^2`,
     `S_1(f) - E_z(f) = H(Z | U) - ∑_j H(Z_j | U, Z_{-j})` and
     `0 ≤ H(Z_U | U, Z_{U^c}) ≤ S_1(f) - E_z(f)` (hence `E_z(f) ≤ B_ZU(f) ≤ S_1(f)`).
* `H2` (**Complementary High-Pivotal-Energy & High-Average-Query Regime**):
  there exists a universal constant `C` such that every Boolean `f` with both
  `(1 / (2 log 2)) · I(f) < E_piv(f)` and expected randomized zero-error query depth
  `exp 1 · I(f) < ∑_k w_k D_k` satisfies `spectralEntropy f ≤ C · totalInfluence f`.

## Proof outline
Given `H1` and `H2` (with constant `C`), set `K := max (4 / log 2) C`. For any Boolean `f`:
- If `E_piv(f) ≤ (1 / (2 log 2)) · I(f)`, `H1`'s `RF-2` gives `H_full(f) ≤ (4 log 2) E_piv(f) ≤ 2 I(f)`,
  hence `spectralEntropy f ≤ (2 / log 2) I(f) ≤ K · I(f)`.
- Else if `I(f) > 0` and `f` admits a finite randomized zero-error decision tree of average depth
  `Dm ≤ exp 1 · I(f)`, `H1`'s `RF-4` gives `H_full(f) ≤ (log(Dm / I(f)) + 3) I(f) ≤ 4 I(f)`,
  hence `spectralEntropy f ≤ (4 / log 2) I(f) ≤ K · I(f)`.
- Otherwise both hypotheses of `H2` hold, giving `spectralEntropy f ≤ C · I(f) ≤ K · I(f)`.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R38

open OMA.S_wpc_entropy_influence_conjecture Real Function Finset
open scoped symmDiff

/-- **Hypothesis 1 (Phase-67 1-Bit Concavity Engine, `RF-1/2`, `RF-3/4`, `OP1-2A`, & `OP1-2B`
Package, proved unconditionally in `R38.H1`)**. -/
def H1 : Prop :=
let L:=negMulLog;let h q:=L q+L (1-q);let t:=2*log 2;let K:=Set.Icc (0:ℝ) 1
let ψ s:=-(L (1+s)+L (1-s))/2;let g q:=ψ (2*√(q-q^2));let u q:=h q-2*(q-q^2);let v q:=h q+g q
let Φ q:=let p:=2*(q-q^2);t/2*p+(1-p)*ψ (p/(1-p));let σ:=StrictConcaveOn ℝ K
(σ u∧σ g∧σ v∧∀ q∈K,(q≤1/2→u q≤L q∧v q≤4*L q)∧(1/2≤q→Φ q≤t*q)∧Φ q≤t*q+(2-t)*q^2)∧
∀ n,let B:=Fin n→Bool;let F:=Finset (Fin n);let E:=B→Bool;let R:=B→ℝ;let r:ℝ:=2⁻¹^n
let A(a:R):=r*∑ x,a x;let C a S:=A fun x=>a x*∏ i∈S,sgn (x i);let H a:=∑ S:F,L (C a S^2)
let J a i:=∑ S with i∈S,C a S^2;let I a:=∑ i,J a i;let k(x:B)i:=update x i !(x i)
let D a i x:=(a x-a (k x i))^2/4;let c a z U:=C (fun x=>a x*a (x∆z)) U^2
let Z a:=(∑ U,L (A (c a · U)))-A fun z=>∑ U,L (c a z U)
let S a:=∑ j,∑ U,A fun z=>L ((c a z U+c a (k z j) U)/2)-(L (c a z U)+L (c a (k z j) U))/2
let m(x:Bool→ℝ):=(x false+x true)/2;let G(f:E)i b x:=f (update x i b);let P f i:=H (sgn∘f)-m fun b=>H (sgn∘G f i b)
let Q f x y z:=∀ T:E→ℝ→ℝ→ℝ→Prop,(∀ b,T (fun _=>b) 0 0 0)→
(∀ f i d q w,(∀ b,T (G f i b) (d b) (q b) (w b))→T f (1+m d) (P f i+m q) (J (sgn∘f) i+m w))→T f x y z
let o s x:=0<I s→let y:=x*v (I s/x);0<x∧H s≤y∧y≤(log (x/I s)+3)*I s
(∀ f:E,let s:=sgn∘f;let p i:=∑ j,A (D (D s i) j);let U:=∑ i,p i
let e u(Y:F):=r*c s (fun i=>decide (i∈Y)) u;let W:=∑ u,∑ Y,L (e u Y);let d:=S s-Z s
let V:=W-∑ u,∑ X∈uᶜ.powerset,L (∑ Y∈u.powerset,e u (X∪Y))
(∀ i,let M:=∑ Y with i∉Y,L (C s Y^2+C s (insert i Y)^2);let q:=J s i
2*(H s-M)-P f i≤u q∧u q≤t*p i∧P f i≤v q∧v q≤4*t*p i)∧
(∀ x∈K,(∑ Y,x^#Y*(1-x)^(n-#Y)*A fun z=>H fun y=>s fun i=>if i∈Y then y i else z i)≤2*t*x^2*U)∧
H s≤2*t*U∧(0<I s→I s/t≤U→H s≤(2*log (U/I s)+2+2*log t)*I s)∧
(∀ x y z,Q f x y z→H s=y∧I s=z∧o s x)∧
(∀ l(w x:Fin l→ℝ),0≤w→∑ i,w i=1→(∀ i,∃ y z,Q f (x i) y z)→ o s (∑ i,w i*x i))∧
d=(W-∑ u,L (∑ Y,e u Y))-∑ j,(W-∑ u,∑ Y with j∉Y,L (e u Y+e u (insert j Y)))∧0≤V∧V≤d)∧
∀ a:R,A (a^2)=1→let q:=J a;Z a≤S a∧S a≤∑ j,Φ (q j)∧((∀ j,q j=0∨1/2≤q j)→S a≤t*I a)∧
S a≤t*I a+(2-t)*∑ j with q j<1/2,q j^2∧∀ M≥0,(∀ j,q j≤M)→S a≤(t+(2-t)*M)*I a

/-- **Hypothesis 2 (Complementary High-Pivotal-Energy & High-Average-Query Regime)**:
there exists a universal constant `C` such that every Boolean function `f : (Fin n → Bool) → Bool`
satisfying `(1 / (2 log 2)) · totalInfluence f < E_piv(f)` and expected randomized zero-error
decision-tree query depth `exp 1 · totalInfluence f < ∑_k w_k D_k` obeys
`spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ n (f : (Fin n → Bool) → Bool),
    let B := Fin n → Bool; let E := B → Bool; let R := B → ℝ
    let A (a : R) := (2 : ℝ)⁻¹ ^ n * ∑ x, a x
    let C' (a : R) (S : Finset (Fin n)) := A fun x => a x * ∏ i ∈ S, sgn (x i)
    let H (a : R) := ∑ S, negMulLog (C' a S ^ 2); let J (a : R) i := ∑ S with i ∈ S, C' a S ^ 2
    let fl (x : B) i := update x i !(x i); let D (a : R) i x := (a x - a (fl x i)) ^ 2 / 4
    let Ep := ∑ i, ∑ j, A (D (D (sgn ∘ f) i) j)
    let m (x : Bool → ℝ) := (x false + x true) / 2
    let G (g : E) i b x := g (update x i b)
    let P (g : E) i := H (sgn ∘ g) - m fun b => H (sgn ∘ G g i b)
    let DT g x y z := ∀ T : E → ℝ → ℝ → ℝ → Prop, (∀ b, T (fun _ => b) 0 0 0) →
      (∀ g' i d q w, (∀ b, T (G g' i b) (d b) (q b) (w b)) →
        T g' (1 + m d) (P g' i + m q) (J (sgn ∘ g') i + m w)) → T g x y z
    (1 / (2 * log 2)) * totalInfluence f < Ep →
    (0 < totalInfluence f → ∀ l (w x : Fin l → ℝ), 0 ≤ w → ∑ i, w i = 1 →
      (∀ i, ∃ y z, DT f (x i) y z) → exp 1 * totalInfluence f < ∑ i, w i * x i) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  refine ⟨max (4 / log 2) C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hspec_eq : spectralEntropy f =
      (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2 := by
    unfold spectralEntropy; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [logb, one_div, log_inv, negMulLog]; ring
  have hC_eq : ∀ (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)),
      (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (sgn ∘ g) x * ∏ i ∈ S, sgn (x i) = fourier g S := fun g S => by
    simp only [S_wpc_entropy_influence_conjecture.fourier, Function.comp_apply, one_div, inv_pow]
  have hI_eq : (∑ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S,
      ((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, (sgn ∘ f) x * ∏ j ∈ S, sgn (x j)) ^ 2) =
      totalInfluence f := by
    simp_rw [hC_eq, Finset.sum_filter]; rw [Finset.sum_comm]; unfold totalInfluence
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
  let B := Fin n → Bool; let E := B → Bool; let R := B → ℝ
  let A (a : R) := (2 : ℝ)⁻¹ ^ n * ∑ x, a x
  let C' (a : R) (S : Finset (Fin n)) := A fun x => a x * ∏ i ∈ S, sgn (x i)
  let H (a : R) := ∑ S, negMulLog (C' a S ^ 2); let J (a : R) i := ∑ S with i ∈ S, C' a S ^ 2
  let fl (x : B) i := update x i !(x i); let D (a : R) i x := (a x - a (fl x i)) ^ 2 / 4
  let Ep := ∑ i, ∑ j, A (D (D (sgn ∘ f) i) j)
  let m (x : Bool → ℝ) := (x false + x true) / 2
  let G (g : E) i b x := g (update x i b)
  let P (g : E) i := H (sgn ∘ g) - m fun b => H (sgn ∘ G g i b)
  let DT g x y z := ∀ T : E → ℝ → ℝ → ℝ → Prop, (∀ b, T (fun _ => b) 0 0 0) →
    (∀ g' i d q w, (∀ b, T (G g' i b) (d b) (q b) (w b)) →
      T g' (1 + m d) (P g' i + m q) (J (sgn ∘ g') i + m w)) → T g x y z
  by_cases hEp : (1 / (2 * log 2)) * totalInfluence f < Ep
  · by_cases hDT : 0 < totalInfluence f → ∀ l (w x : Fin l → ℝ), 0 ≤ w → ∑ i, w i = 1 →
        (∀ i, ∃ y z, DT f (x i) y z) → exp 1 * totalInfluence f < ∑ i, w i * x i
    · exact (hC n f hEp hDT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI_nn)
    · push Not at hDT
      obtain ⟨hIpos, l, w, x, hw, hw1, hDTk, hDm_le⟩ := hDT
      have hrf4 := ((h1.2 n).1 f).2.2.2.2.2.1 l w x hw hw1 hDTk (by simpa only [hI_eq] using hIpos)
      dsimp only at hrf4
      rw [hI_eq] at hrf4
      have hDm_pos : 0 < ∑ i, w i * x i := hrf4.1
      have hlog_le : log ((∑ i, w i * x i) / totalInfluence f) ≤ 1 := by
        calc log ((∑ i, w i * x i) / totalInfluence f)
            ≤ log (exp 1) := log_le_log (div_pos hDm_pos hIpos) ((div_le_iff₀ hIpos).mpr hDm_le)
          _ = 1 := log_exp 1
      have hH_le : (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) ≤ 4 * totalInfluence f := by
        have h1' : (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) ≤
            (log ((∑ i, w i * x i) / totalInfluence f) + 3) * totalInfluence f := by
          have := hrf4.2.1.trans hrf4.2.2
          simpa only [hC_eq] using this
        nlinarith
      rw [hspec_eq]
      calc (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2
          ≤ (4 * totalInfluence f) / log 2 := div_le_div_of_nonneg_right hH_le hlog2.le
        _ = (4 / log 2) * totalInfluence f := by ring
        _ ≤ max (4 / log 2) C * totalInfluence f :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hI_nn
  · push Not at hEp
    have hrf2 := ((h1.2 n).1 f).2.2.1
    dsimp only at hrf2
    have hH_le : (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) ≤ 4 * totalInfluence f := by
      have h1' : (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) ≤ 2 * (2 * log 2) * Ep := by
        simpa only [hC_eq, Ep, A, D, fl] using hrf2
      have h2' : 2 * (2 * log 2) * Ep ≤ 2 * totalInfluence f := by
        have hm := mul_le_mul_of_nonneg_left hEp (by positivity : 0 ≤ 2 * (2 * log 2))
        have hsimp : 2 * (2 * log 2) * (1 / (2 * log 2) * totalInfluence f) = 2 * totalInfluence f := by
          field_simp [hlog2.ne']
        linarith
      linarith
    rw [hspec_eq]
    calc (∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)) / log 2
        ≤ (4 * totalInfluence f) / log 2 := div_le_div_of_nonneg_right hH_le hlog2.le
      _ = (4 / log 2) * totalInfluence f := by ring
      _ ≤ max (4 / log 2) C * totalInfluence f :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hI_nn

end OMA.R_wpc_entropy_influence_conjecture_R38
