import OMAReductions.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
把给定高度范围内的消失链存在性和由消失链推出列高度界的论证分开。
-/
open NumberField Height IsDedekindDomain Module Real Matrix Filter Function
open scoped NNReal
namespace OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1

open MvPolynomial
open scoped NNReal
set_option maxHeartbeats 1800000 in
theorem polynomialVanishing (F : Type) [Field F] [NumberField F] :
    let ball := fun b : ℝ => {x : 𝓞 F | x ∈ (⊤ : Subring (𝓞 F)) ∧ house (x : F) ≤ Real.exp b}
    let small := fun (b : ℝ) (g : ℕ) (ι : Type) (f : MvPolynomial ι (𝓞 F)) =>
      ∀ P : ℕ → ℕ → MvPolynomial ι (𝓞 F) → Prop,
        (∀ {N d} (z : ℤ), z.natAbs ≤ N → P N d z) →
        (∀ {N M d a b}, P N d a → P M d b → P (N+M) d (a+b)) →
        (∀ {N d x a}, x ∈ C '' ball b ∪ Set.range X → P N d a → P N (d+1) (x*a)) →
        P (2^g) g f
    let discr := 8 * (1 + Real.log (finrank ℚ F)) + Real.log (rootDiscr F)
    ∃ P : Prop, P ↔
    ∀ (a s n Y : ℕ) (Λ H : ℝ), 0 < n → 256*n ≤ Y → a ∈ Set.Ioc s Y → 0 ≤ Λ →
      (Y : ℝ) ^ (2 ^ 35 * ((s + 3) ^ 2 * a * n)) *
        (1 + Real.log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H →
      (Y : ℝ) ^ (2 ^ 13 * ((s + 3) ^ 2 * a * n)) * (Λ + discr) ≤ H →
      ∀ M ∈ ball (Y ^ 12 * H - 1), M ≠ 0 →
      ∃ t : ℕ, Real.log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
      let k := Y ^ 20
      ∀ (ι : Type) [Fintype ι] (e : ι → ℕ) (u : ι) (η δ : Type) [Fintype δ]
        (l : Option η → ι) (D : δ → MvPolynomial η (𝓞 F)) (d : ℕ)
        (R : ι → MvPolynomial ((ι ⊕ η) ⊕ δ) (𝓞 F)),
      (∀ i, 0 < e i) → e u = 1 → (∀ o, e (l o) = e (l none)) →
      (∀ i, e i + (1+d) * e (l none) ≤ k) → Fintype.card ι ≤ a →
      ∀ (y : ι → 𝓞 F) (z : (ι ⊕ η) ⊕ δ → F),
      (∀ I : Finset δ, small Λ d η (∏ j ∈ I, D j)) →
      (∀ i, small Λ k _ (R i)) →
      (∀ i, y i ∈ ball (e i * Real.log t + 1)) →
      (∀ j, eval₂ (algebraMap _ F) (z ∘ Sum.inl) (rename Sum.inr (D j)) * z (.inr j) = 1) →
      (∀ i, z (.inl (.inl i)) = y i) →
      (∀ i, (y (l (some i)) : F) = z (.inl (.inr i)) * y (l none)) →
      eval (y ∘ l) (X none * ∑ i ∈ Finset.range (d+1),
        X none ^ (d-i) * rename some (homogeneousComponent i (∏ j, D j))) = M →
      (∀ i, aeval z (R i) = 0) → y u = t →
      ∀ N : ℕ, ∃ p : ℕ, N < p ∧ ∃ hp : Fact p.Prime,
      letI := hp
      let K := AlgebraicClosure (ZMod p)
      ∃ (S : Type) (rS : CommRing S),
      letI := rS
      ∃ alg : Algebra K S,
      letI := alg
      let B := (ι ⊕ η) ⊕ δ
      ∃ (σ : 𝓞 F →+* WittVector p K) (x : B → WittVector p S)
        (T : ℕ → Set (Valuation S ℝ≥0 × ℝ≥0)) (projK : S →ₐ[K] K),
      let f := (WittVector.map (algebraMap K S)).comp σ
      let W := fun (v : Valuation S ℝ≥0) (c : ℝ) (q : WittVector p S) =>
        ∀ j < n, (v (q.coeff j) : ℝ) ≤ Real.exp (p ^ j • c)
      let L := Σ _ : B, Fin n
      let wt : L → ℕ := fun v => p ^ (v.2 : ℕ) • (1 : B → ℕ) v.1
      let values := (restrictSupport K {b | Finsupp.weight wt b ≤ k*p^(n-1)}).map
        (aeval (R := K) (fun v : L => (x v.1).coeff v.2)).toLinearMap
      (∀ j, eval₂ f (x ∘ Sum.inl) (rename Sum.inr (D j)) * x (.inr j) = 1) ∧
      (∀ a, ∀ V ∈ T a, ∀ i, W V.1 V.2 (x i)) ∧
      (∀ a, ∀ G ∈ values,
        (∀ V ∈ T a, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
          (∀ i : ι, W V.1 (α * (e i + n : ℝ) + r) (eval₂ f x (X (.inl (.inl i))))) →
          (V.1 (WittVector.ghostComponent (n - 1) (eval₂ f x (X (.inl (.inl u)) ^ k)) * G) : ℝ) ≤
            Real.exp ((α * (k - 1 : ℝ) + k*r) * p ^ (n-1))) →
        (∀ V ∈ T (a+1), (V.1 G : ℝ) ≤ Real.exp (-(k * (V.2 : ℝ)) * p ^ (n-1))) ∧
        (a < s → projK G = 0)) ∧
      (∀ i a, ∀ V ∈ T a, W V.1 (-(k * (V.2 : ℝ))) (eval₂ f x (R i))) := by
  exact ⟨_, Iff.rfl⟩

def H1 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], (3 ^ 5 : ℝ)⁻¹ < (optimalVolumeGain K).exists.choose →
  (polynomialVanishing K).choose

def H2 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], (polynomialVanishing K).choose →
  let d :=  finrank ℚ K
  ∀ {ι φ:Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [Nontrivial ι]
   (L J g:ℝ) (X:ℕ) (A:φ→Matrix ι ι (𝓞 K)) (Y:Matrix ι ι K) (t:ι→ℝ) (j:ι)
   (w:InfinitePlace K→φ) (v:FinitePlace K→φ)
   (a:InfinitePlace K→ι→ℝ) (b:FinitePlace K→ι→ℝ)
   (S:Finset (FinitePlace K)),
   let n := Fintype.card ι
   let q := Fintype.card φ
   let r := q+d
   let V := ∑ i, ((∑ u, u.mult*a u i)+∑ᶠ u, b u i)/d
   let M := fun c => (A c).map (algebraMap _ K)
   (∀ c, (M c).det≠0)→(∀ c i l, house (A c i l:K)≤exp L) →
   8*(1+log d)+log (rootDiscr K)≤L →
   (∑ u ∈ S, log (Ideal.absNorm u.maximalIdeal.asIdeal))/d≤L →
   (∀ u ∉ S, b u=0)→0≤a→0≤b →
   Y.det≠0→(∀ i l, absLogHeight₁ (Y i l)≤8*J) →
   (∀ (u:InfinitePlace K) i l, u ((M (w u)*ᵥ Y.col l) i)≤exp (a u i+t l)) →
   (∀ (u:FinitePlace K) i l, u ((M (v u)*ᵥ Y.col l) i)≤exp (b u i)) →
   8≤X→(∀ i, |t i|≤J)→0≤g→(∀ i≠j, t j+g≤t i) →
   2^(2^48*(5*(q+1)*n^2)*X^4*(max ((r+1)*n) X).size^3)*L≤J →
   V≤2*J→(2*n+1/8)*J≤(X+1)*(g-V-∑ i, t i) →
   (r:ℕ)*X*(logHeight (Y.col j)/d)≤J

theorem main : H1 → H2 → OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro vanish conclude K fk nk gain
  exact @conclude K fk nk (@vanish K fk nk gain)

end OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1_H1_R1_H2_R1
