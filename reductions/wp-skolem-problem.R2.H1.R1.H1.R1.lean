import OMAReductions.R_wp_skolem_problem_R2_H1_R1
import Mathlib

/-!
将显式子空间定理归约为数域上赋范基的高度界。
H1 中 a 和 b 分别记录无穷处及有限处的对数边长，有限处的局部次数已计入 b。
H2 用外幂将相邻极小值的间隔转化为首项间隔，并给出零化向量的高度。
-/
open NumberField Height Module Real Matrix
namespace OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], let d := finrank ℚ K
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

def H2 : Prop :=
  ∀ {K : Type} [Field K] [NumberField K], let d := finrank ℚ K
  (∀ {ι φ:Type} [Fintype ι] [DecidableEq ι] [Fintype φ] [Nontrivial ι]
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
   (r:ℕ)*X*(logHeight (Y.col j)/d)≤J) →
  ∀ {n R : ℕ} (F : Finset (Fin n → K)), F.card=R → ∀ {η : ℝ},
   (∀ a∈F, logHeight (Fin.cons 1 a : Fin (n+1) → K)/d≤η) →
   ∀ (S : Finset (FinitePlace K))
   (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K),
   (∀ w i, L w i∈F) → (∀ v∈S, ∀ i, M v i∈F) →
   (∀ w, LinearIndependent K (L w)) → (∀ v∈S, LinearIndependent K (M v)) →
   ∀ (t : ℕ) {x : Fin n → K}, x≠0 → ∀ {H : ℝ}, mulHeight x≤H →
   (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x)/⨆ j, w (x j))^w.mult)*
   ∏ v∈S, ∏ i, v (M v i ⬝ᵥ x)/⨆ j, v (x j)≤H ^ (-(n+1/(t+1)) : ℝ) →
   2^((16*(n+R+1))^(3*n+37)*(t+1)^4*(Nat.log 2 ((d+1)*(t+1))+1)^3)*
   (1+η+log |(discr K : ℝ)|+(∑ v∈S, log (Ideal.absNorm v.maximalIdeal.asIdeal))/d)
  ≤log H/d →
   ∃ y : Fin n → K, y≠0∧y ⬝ᵥ x=0∧logHeight y/d≤4^n*(n+1)^2*(1+η)

theorem main : H1 → H2 → OMA.R_wp_skolem_problem_R2_H1_R1.H1 := by
  intro gap lift K fk nk d n R hd
  subst d
  exact @lift K fk nk (@gap K fk nk) n R

end OMA.R_wp_skolem_problem_R2_H1_R1_H1_R1
