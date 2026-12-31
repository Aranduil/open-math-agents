import OMAStatements.S_oeis_a349229
import Mathlib

/- 基于 OpenAI 的 Ordinary two-point correlations of multiplicative functions
   (openai/math, 0364b3e06d1c3b91010358658966a9ae79491f15, Apache 2.0)
   及其所用的 PrimeNumberTheoremAnd、StrongPNT 中的引理，经裁剪和适配。 -/
open Filter ArithmeticFunction OMA.S_oeis_a349229

namespace A349229

theorem asCorrelation (n : ℕ) :
    (a n : ℂ) = ∑ k ∈ Finset.Icc 1 n,
      (liouville k : ℂ) * (liouville (k + 1) : ℂ) := by
  rw [a, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
  rw [liouville_apply hk'.ne', liouville_apply (Nat.succ_ne_zero k), Int.cast_mul]

-- 将普通二点相关的对数幂估计特化到 k 与 k+1。
theorem of_log_saving
    (h : ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
      0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
        ‖∑ k ∈ Finset.Icc 1 ⌊X⌋₊, (liouville (a₁ * k + b₁) : ℂ) *
          (liouville (a₂ * k + b₂) : ℂ)‖ ≤ C * X / Real.rpow (Real.log X) c) :
    type_of% @OMA.S_oeis_a349229.main := by
  obtain ⟨c, hc, hl⟩ := h
  obtain ⟨C, _, hC⟩ := hl 1 1 0 1 (by decide) (by decide) (by decide)
  have ht : Tendsto (fun n : ℕ => C / (Real.log (n : ℝ)) ^ c) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [eventually_ge_atTop (3 : ℕ), ht.eventually (gt_mem_nhds hε)] with n hn he
  have hN := hC n (by exact_mod_cast hn)
  simp only [Nat.floor_natCast, one_mul, Nat.add_zero, ← asCorrelation, Complex.norm_intCast] at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
  calc
    _ ≤ _ := hN
    _ = C / Real.rpow (Real.log (n : ℝ)) c * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt he) (Nat.cast_nonneg n)

end A349229

namespace OMA.R_oeis_a349229_R1
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Real (sqrt)
open scoped Real
def H1 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  (∃ C B:ℝ,0< C ∧ ∀ x y:ℝ,B≤ x→1≤ x→2≤ y→∀ P:Finset ℕ,(∀ p∈P,p.Prime ∧ y≤ p ∧ (p:ℝ)≤2*y)→
  ∀ (a:ℕ→ℂ) (S:Finset ℝ),(∀ t∈S,|t|≤ E x)→(∀ t∈S,∀ s∈S,t≠s→1≤|t-s|)→
  (∑ t∈S,‖∑ p∈P,a p*Complex.exp ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑ p∈P,‖a p‖^2/L p) ∧ (∀ᶠ X:ℕ in atTop,∀ u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑ p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ)) ∧ (∃ K:ℝ,0≤ K ∧ ∀ᶠ X:ℕ in atTop,∀ q:ℕ,0< q→(q:ℝ)≤(L X)^(1/125:ℝ)→
  ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→ (1/10:ℝ)*L (L X)-K≤ d (fun n=> ArithmeticFunction.liouville n) X q χ t) ∧ ((∃ C B:ℝ,0< C ∧ 1< B ∧ ∀ (x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀ p∈P,p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H) ∧ (∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ x:ℝ,2≤ x→|(∑ n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*Real.sqrt (L x)))) ∧ (∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))

def H2 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈S (u Q j)\S (l P Q j),p∣n then f n else 0
  ((∃C B:ℝ,0< C∧1< B∧∀(x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀p∈P,p.Prime∧x<(p:ℝ)∧(p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H)∧(∃c C:ℝ,0< c∧0≤ C∧∀x:ℝ,2≤ x→|(∑n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*sqrt (L x))))→(∃C B:ℝ,0< C∧∀x y:ℝ,B≤ x→1≤ x→2≤ y→∀P:Finset ℕ,(∀p∈P,p.Prime∧y≤ p∧(p:ℝ)≤2*y)→
  ∀(a:ℕ→ℂ) (S:Finset ℝ),(∀t∈S,|t|≤ E x)→(∀t∈S,∀s∈S,t≠s→1≤|t-s|)→
  (∑t∈S,‖∑p∈P,a p*Z ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑p∈P,‖a p‖^2/L p)→(∀ᶠ X:ℕ in atTop,∀u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ))→
  ∃C:ℝ,0< C∧∃b:ℝ,∃z:ℕ,∀X H:ℕ,z≤ X→10≤ H→H≤ X→1≤ L H→1≤ L (L H)→∀M:ℝ,0≤ M→
  let W:=min ((L H)^5) (min ((L X)^(1/125:ℝ)) (E (M/3)))
  let w:=sqrt (W^(2/5:ℝ))
  let h:=if H≤ E w then H else ⌊E (w/2)⌋₊
  let P:=W^500000
  let Q:=(h:ℝ)/W^3
  b≤ W→∀Y:ℕ,X≤ Y→Y+h≤2*X→∀J:ℕ,1≤ J→
  (∀n:ℕ,⌈sqrt X⌉₊≤ n→n≤2*X→200*L (L n)+1≤ L (l P Q J)∧∀j∈Icc 1 J,u Q j≤ E (sqrt (L n)))→
  ∀f:ℕ→ℂ,f 1=1→((∀m n:ℕ,0< m→0< n→m.Coprime n→f (m*n)=f m*f n))→A f→(∀q:ℕ,0< q→(q:ℝ)≤ min ((L X)^(1/125:ℝ)) ((L H)^5)→
    ∀(χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→M≤∑p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Z ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ))→∀r:ℤ,∀q:ℕ,0< q→(q:ℝ)≤ W→∀a:ℝ,|a|≤ W/((h:ℝ)*q)→
  (∫y in (0:ℝ)..Y,‖∑n∈Icc (⌊y⌋₊+1) ⌊y+h⌋₊,F P Q J f n*Z ((2*π*((r:ℝ)/q+a)*n:ℝ)*Complex.I)‖)≤ C*Y*h*(E (-M/20)+(L (L H)/L H+(L X)^(-1/700:ℝ)))

def H3 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let B (f:ℕ→ℂ):=(∀ m n:ℕ,0< m→0< n→m.Coprime n→f (m*n)=f m*f n)
  let A (f:ℕ→ℂ):=∀ n:ℕ,0< n→‖f n‖≤1
  let D (f:ℕ→ℂ) (X H:ℕ) (M:ℝ):=∀ q:ℕ,0< q→(q:ℝ)≤ min ((L X)^(1/125:ℝ)) ((L H)^5)→
    ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→M≤ d f X q χ t
  let I (f:ℕ→ℂ) (X H:ℕ) (a:ℝ):=∫ y in (0:ℝ)..X,‖∑ n∈Icc (⌊y⌋₊+1) ⌊y+H⌋₊,f n*Complex.exp ((2*Real.pi*a*n:ℝ)*Complex.I)‖
  let R (X H:ℕ):=L (L H)/L H+(L X)^(-1/700:ℝ)
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀ j∈Icc 1 J,∃ p∈S (u Q j) \ S (l P Q j),p∣n then f n else 0
  (∃ C:ℝ,0< C ∧ ∃ b:ℝ,∃ z:ℕ,∀ X H:ℕ,z≤ X→10≤ H→H≤ X→1≤ L H→1≤ L (L H)→∀ M:ℝ,0≤ M→
  let W:=min ((L H)^5) (min ((L X)^(1/125:ℝ)) (E (M/3)))
  let w:=Real.sqrt (W^(2/5:ℝ))
  let h:=if H≤ E w then H else ⌊E (w/2)⌋₊
  let P:=W^500000
  let Q:=(h:ℝ)/W^3
  b≤ W→∀ Y:ℕ,X≤ Y→Y+h≤2*X→∀ J:ℕ,1≤ J→
  (∀ n:ℕ,⌈Real.sqrt X⌉₊≤ n→n≤2*X→200*L (L n)+1≤ L (l P Q J) ∧ ∀ j∈Icc 1 J,u Q j≤ E (Real.sqrt (L n)))→
  ∀ f:ℕ→ℂ,f 1=1→B f→A f→D f X H M→∀ r:ℤ,∀ q:ℕ,0< q→(q:ℝ)≤ W→∀ a:ℝ,|a|≤ W/((h:ℝ)*q)→
  I (F P Q J f) Y h ((r:ℝ)/q+a)≤ C*Y*h*(E (-M/20)+R X H))→
  ∃ C:ℝ,0< C ∧ ∀ X H:ℕ,10≤ H→H≤ X→∀ f:ℕ→ℂ,B f→A f→∀ M:ℝ,D f X H M→∀ a:ℝ,
  I f X H a≤ C*H*X*(E (-M/20)+R X H)

def H4 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let B (f:ℕ→ℂ):=(∀ m n:ℕ,0< m→0< n→m.Coprime n→f (m*n)=f m*f n)
  let A (f:ℕ→ℂ):=∀ n:ℕ,0< n→‖f n‖≤1
  let D (f:ℕ→ℂ) (X H:ℕ) (M:ℝ):=∀ q:ℕ,0< q→(q:ℝ)≤ min ((L X)^(1/125:ℝ)) ((L H)^5)→
    ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→M≤ d f X q χ t
  let I (f:ℕ→ℂ) (X H:ℕ) (a:ℝ):=∫ y in (0:ℝ)..X,‖∑ n∈Icc (⌊y⌋₊+1) ⌊y+H⌋₊,f n*Complex.exp ((2*Real.pi*a*n:ℝ)*Complex.I)‖
  let R (X H:ℕ):=L (L H)/L H+(L X)^(-1/700:ℝ)
  (∃ K:ℝ,0≤ K ∧ ∀ᶠ X:ℕ in atTop,∀ q:ℕ,0< q→(q:ℝ)≤(L X)^(1/125:ℝ)→
  ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→ (1/10:ℝ)*L (L X)-K≤ d (fun n=> ArithmeticFunction.liouville n) X q χ t)→(∃ C:ℝ,0< C ∧ ∀ X H:ℕ,10≤ H→H≤ X→∀ f:ℕ→ℂ,B f→A f→∀ M:ℝ,D f X H M→∀ a:ℝ,
  I f X H a≤ C*H*X*(E (-M/20)+R X H))→(∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ (o:Bool) (x:ℝ),2≤ x→
  |(∑ p∈Icc 0 ⌊x⌋₊,@ite ℝ (p.Prime ∧ (if o then p%5=1 else p%5≠1)) (Classical.propDecidable _) (L p) 0)-(if o then 1/4 else 3/4)*x|≤ C*x*E (-c*Real.sqrt (L x)))→
  ∃ c:ℝ,0< c ∧ ∀ a₁ a₂ b₁ b₂:ℕ,0< a₁→0< a₂→a₁*b₂≠a₂*b₁→∃ C:ℝ,0< C ∧ ∀ X:ℝ,3≤ X→
  ‖∑ k ∈ Icc 1 ⌊X⌋₊,(ArithmeticFunction.liouville (a₁*k+b₁):ℂ)*ArithmeticFunction.liouville (a₂*k+b₂)‖≤ C*X/(L X)^c

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a349229.main := by
  intro primes major shortSum assemble
  obtain ⟨sparse,high,dist,aux,theta⟩ := primes
  exact A349229.of_log_saving (assemble dist (shortSum (major aux sparse high)) theta)
end OMA.R_oeis_a349229_R1
