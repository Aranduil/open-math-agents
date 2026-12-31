import OMAStatements.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117
import Mathlib

-- Reduction primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R3
-- Credit: @GearoidDC
-- Credit: @laurilehtinen (Left to Solve, Apache-2.0)
-- Adapted from OpenAI's number field proof (Apache-2.0).
/- P-0117 via the mean square of the logarithmically shifted Chebyshev error.
   Split the comparison at the diagonal obstruction, the tensor profile
   over number fields and cancellation of the Frobenius residues. This
   keeps the analytic application in H4. The deduction below separates
   higher prime powers from prime-free intervals by disjoint integration.
   Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis
   Source: https://github.com/lefttosolve2/open-math-agents/blob/a7bb6f5145b4ad124faca02cf81d039df9d17be6/reductions/ERH.extended_riemann_hypothesis.R1.H2.R4.H2.R1.H2.R2.lean
   Source: https://github.com/lefttosolve2/open-math-agents/blob/a7bb6f5145b4ad124faca02cf81d039df9d17be6/reductions/ERH.extended_riemann_hypothesis.R1.H2.R4.H2.R1.H2.R2.H3.R1.H1.R1.lean
   Source: https://github.com/lefttosolve2/open-math-agents/blob/a7bb6f5145b4ad124faca02cf81d039df9d17be6/proofs/ERH.extended_riemann_hypothesis.R1.H2.R4.H2.R1.H2.R2.H3.R1.H1.R1.H4.lean
-/
namespace OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R3
open IsDedekindDomain NumberField Real MeasureTheory
open scoped Classical

/-- Finite integer tables cannot uniformly approximate the crossing tensor. -/
def H1 : Prop :=
  ¬ (∀ B D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    let L := fun n : ℕ => Fin (2 ^ n)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (a b c d : (k : Fin r) → L w → L (u k) → L (v k) → ℤ),
      r ≤ 2 ^ (w / D) ∧ (∀ k, u k + v k ≤ w) ∧
      (∀ k, |e k| ≤ (C * w : ℕ) ∧
        (∀ x i j, |a k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |b k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |c k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |d k x i j| ≤ 2 ^ (C * w))) ∧
      ∀ x₁ x₂ x₃ x₄ : L w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ k, (2 : ℝ) ^ e k * ↑(∑ i, ∑ j, ∑ m, ∑ n,
           a k x₁ i n * b k x₂ i m * c k x₃ j m * d k x₄ j n : ℤ))
         - 2 ^ (B * w) * z| ≤ (2 ^ (B * w))⁻¹)

/-- From that obstruction to a multiplicative profile resisting small errors. -/
def H2 : Prop :=
  (¬ (∀ B D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    let L := fun n : ℕ => Fin (2 ^ n)
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (a b c d : (k : Fin r) → L w → L (u k) → L (v k) → ℤ),
      r ≤ 2 ^ (w / D) ∧ (∀ k, u k + v k ≤ w) ∧
      (∀ k, |e k| ≤ (C * w : ℕ) ∧
        (∀ x i j, |a k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |b k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |c k x i j| ≤ 2 ^ (C * w)) ∧
        (∀ x i j, |d k x i j| ≤ 2 ^ (C * w))) ∧
      ∀ x₁ x₂ x₃ x₄ : L w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ k, (2 : ℝ) ^ e k * ↑(∑ i, ∑ j, ∑ m, ∑ n,
           a k x₁ i n * b k x₂ i m * c k x₃ j m * d k x₄ j n : ℤ))
         - 2 ^ (B * w) * z| ≤ (2 ^ (B * w))⁻¹)) →
  ∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let L:=fun X:Type=>P→X→X→Prop
  let G:=fun {X}(l:L X)=>Finite X∧Nonempty X∧(∀s, Equivalence (l s))∧
  (∀x y,(∀s,l s x y)→x=y)∧(∀f:P→X,∃x,∀s,l s x (f s))
  ∃ v:∀{X},L X→(X→ℂ)→ℝ,
  (∀{X} (l:L X),G l→v l 0=0∧(∀t,0≤v l t)∧
  (∀{Y} (m:L Y),G m→∀ (t:X→ℂ) (c:ℂ) (S:Finset P) (f:P→X→Y→ℂ),
  (∀s x y a b,l s x y→m s a b→f s x a=f s y b)→
  v m (fun y=>∑ᶠ x,t x*(c*∏s∈S,f s x y))≤v l t)∧
  (∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→
  ¬∀n:ℕ,∃e:(Fin n→X)→K,
  (∀w:InfinitePlace K,sqrt (∑ᶠ x,w (e x)^2)≤exp (-(n:ℝ)))∧
  v (fun s (x y:Fin n→X)=>∀i,l s (x i) (y i)) (fun x=>((∏i,t (x i))-e x:K))≤
  exp (n*(log (v l (K.subtype ∘ t))-1)))∧
  ∀ t (a:ℝ),0<a→v (fun s x y=>∀z:P,a•z=s→l z x y) t=(v l t)^a)∧
  (∀{I} [Fintype I] {X:I→Type} (l:∀i,L (X i)) (t:∀i,X i→ℂ),
  (∀i,G (l i))→v (fun s (x y:∀i,X i)=>∀i,l i s (x i) (y i))
  (fun x=>∏i,t i (x i))=∏i,v (l i) (t i))∧
  (∀S:Finset P,∃c:ℝ,0≤c∧∀{X} (l:L X),G l→(∀s∉S,∀x y,l s x y)→
  ∀{I:Type} [Fintype I] [Nonempty I] (t:I→X→ℂ),∃i,v l (∑j,t j)≤v l (t i)*2^(c*logb 2 (Nat.card I)))∧
  ∀a b:P,v (fun s (x y:Bool×Bool)=>(s=a→x.1=y.1)∧(s=b→x.2=y.2))
  (fun x=>if x.1=x.2 then 1 else 0)=2^dist a b

/-- The profile and unramified principal primes force residue cancellation. -/
def H3 : Prop :=
  (∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let L:=fun X:Type=>P→X→X→Prop
  let G:=fun {X}(l:L X)=>Finite X∧Nonempty X∧(∀s, Equivalence (l s))∧
  (∀x y,(∀s,l s x y)→x=y)∧(∀f:P→X,∃x,∀s,l s x (f s))
  ∃ v:∀{X},L X→(X→ℂ)→ℝ,
  (∀{X} (l:L X),G l→v l 0=0∧(∀t,0≤v l t)∧
  (∀{Y} (m:L Y),G m→∀ (t:X→ℂ) (c:ℂ) (S:Finset P) (f:P→X→Y→ℂ),
  (∀s x y a b,l s x y→m s a b→f s x a=f s y b)→
  v m (fun y=>∑ᶠ x,t x*(c*∏s∈S,f s x y))≤v l t)∧
  (∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→
  ¬∀n:ℕ,∃e:(Fin n→X)→K,
  (∀w:InfinitePlace K,sqrt (∑ᶠ x,w (e x)^2)≤exp (-(n:ℝ)))∧
  v (fun s (x y:Fin n→X)=>∀i,l s (x i) (y i)) (fun x=>((∏i,t (x i))-e x:K))≤
  exp (n*(log (v l (K.subtype ∘ t))-1)))∧
  ∀ t (a:ℝ),0<a→v (fun s x y=>∀z:P,a•z=s→l z x y) t=(v l t)^a)∧
  (∀{I} [Fintype I] {X:I→Type} (l:∀i,L (X i)) (t:∀i,X i→ℂ),
  (∀i,G (l i))→v (fun s (x y:∀i,X i)=>∀i,l i s (x i) (y i))
  (fun x=>∏i,t i (x i))=∏i,v (l i) (t i))∧
  (∀S:Finset P,∃c:ℝ,0≤c∧∀{X} (l:L X),G l→(∀s∉S,∀x y,l s x y)→
  ∀{I:Type} [Fintype I] [Nonempty I] (t:I→X→ℂ),∃i,v l (∑j,t j)≤v l (t i)*2^(c*logb 2 (Nat.card I)))∧
  ∀a b:P,v (fun s (x y:Bool×Bool)=>(s=a→x.1=y.1)∧(s=b→x.2=y.2))
  (fun x=>if x.1=x.2 then 1 else 0)=2^dist a b) →
  (∀ (K:Type) [Field K] [NumberField K] (n:ℕ),∃v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  I.IsPrincipal∧I.ramificationIdx ℤ=1∧I.absNorm.Prime∧n<I.absNorm) →
  ∀(K:Type)[Field K][NumberField K][IsGalois ℚ K][Fintype Gal(K/ℚ)]
  (r:Gal(K/ℚ)→ℂ→ℂ)(w:Gal(K/ℚ)→Nat.Primes→ℝ),
  let d:=Module.finrank ℚ K
  (∀g p,w g p=(∑ᶠ v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  if (p.val:𝓞 K)∈I∧I.ramificationIdx ℤ=1∧∀x:𝓞 K,g•x-x^p.val∈I
  then (I.inertiaDeg ℤ:ℝ)/d else 0)*(((p.val:ℝ)-1)/p.val^2*log p.val))→
  (∀g,(∀z:ℂ,z.re=1→ r g z=if z=1 then 1/(d:ℂ) else 0)∧∃F:ℂ→ℂ,
  (∀z:ℂ,1/2<z.re→AnalyticAt ℂ (fun s=>F s-r g z/(s-z)) z) ∧
  ∀z:ℂ,1<z.re→ r g z=0∧HasSum (fun p=>(w g p:ℂ)*Complex.exp ((1-z)*↑(log p.val))) (F z))→
  (∀x:ℝ,1/2<x→x<1→∑g,r g x=0)→
  ∀g(z:ℂ),1/2<z.re→z.re<1→ r g z=0

/-- The residue implication suffices for the shifted Chebyshev mean square. -/
def H4 : Prop :=
  ((∀ (K:Type) [Field K] [NumberField K] (n:ℕ),∃v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  I.IsPrincipal∧I.ramificationIdx ℤ=1∧I.absNorm.Prime∧n<I.absNorm) →
  ∀(K:Type)[Field K][NumberField K][IsGalois ℚ K][Fintype Gal(K/ℚ)]
  (r:Gal(K/ℚ)→ℂ→ℂ)(w:Gal(K/ℚ)→Nat.Primes→ℝ),
  let d:=Module.finrank ℚ K
  (∀g p,w g p=(∑ᶠ v:HeightOneSpectrum (𝓞 K),let I:=v.asIdeal
  if (p.val:𝓞 K)∈I∧I.ramificationIdx ℤ=1∧∀x:𝓞 K,g•x-x^p.val∈I
  then (I.inertiaDeg ℤ:ℝ)/d else 0)*(((p.val:ℝ)-1)/p.val^2*log p.val))→
  (∀g,(∀z:ℂ,z.re=1→ r g z=if z=1 then 1/(d:ℂ) else 0)∧∃F:ℂ→ℂ,
  (∀z:ℂ,1/2<z.re→AnalyticAt ℂ (fun s=>F s-r g z/(s-z)) z) ∧
  ∀z:ℂ,1<z.re→ r g z=0∧HasSum (fun p=>(w g p:ℂ)*Complex.exp ((1-z)*↑(log p.val))) (F z))→
  (∀x:ℝ,1/2<x→x<1→∑g,r g x=0)→
  ∀g(z:ℂ),1/2<z.re→z.re<1→ r g z=0) →
  ∃ C' : ℝ, 0 < C' ∧ ∀ Δ δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
      MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2 ≤
        C' * Δ * (Real.log (1 / Δ + 10)) ^ 2 / δ ^ 2

-- Credit: @laurilehtinen (adapted by @GearoidDC for P-0117, Apache-2.0)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fdfae947e3b0bbc4f7eafd3d624b38ce5c5343c/proofs/primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R1.H2.lean
open Real MeasureTheory Filter Topology Finset

private lemma exp_sub_one_le_two_mul {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) :
    Real.exp Δ ≤ 1 + 2 * Δ := by
  have hbound := Real.exp_bound (x := Δ) (by rw [abs_of_pos hΔ0]; linarith) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial, Nat.cast_one,
    div_one, pow_one, zero_add] at hbound
  rw [abs_le] at hbound
  have h1 : |Δ| ^ 2 * ((2 : ℕ) + 1) / ((2 : ℕ).factorial * (2 : ℕ)) ≤ Δ := by
    rw [abs_of_pos hΔ0]; norm_num; nlinarith
  linarith

private lemma log_add_half_sub_log_ge {x X : ℝ} (hx1 : 1 ≤ x) (hxX : x ≤ X) :
    1 / (4 * X) ≤ Real.log (x + 1 / 2) - Real.log x := by
  have hxpos : 0 < x := by linarith
  have hXpos : 0 < X := by linarith
  have h1 : Real.log (x + 1 / 2) - Real.log x = Real.log ((x + 1 / 2) / x) :=
    (Real.log_div (by linarith) hxpos.ne').symm
  rw [h1]
  have hpos : 0 < (x + 1 / 2) / x := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hsimp : 1 - ((x + 1 / 2) / x)⁻¹ = 1 / (2 * x + 1) := by
    field_simp [hxpos.ne', (show 2 * x + 1 ≠ 0 by linarith)]; ring
  rw [hsimp] at hlog
  have hle : 1 / (4 * X) ≤ 1 / (2 * x + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  exact hle.trans hlog

private lemma psi_eq_of_no_primePow {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hno : ∀ m : ℕ, a < (m : ℝ) → (m : ℝ) ≤ b → ¬ IsPrimePow m) :
    Chebyshev.psi b = Chebyshev.psi a := by
  rw [Chebyshev.psi, Chebyshev.psi]
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hsub : Finset.Ioc 0 ⌊a⌋₊ ⊆ Finset.Ioc 0 ⌊b⌋₊ := Finset.Ioc_subset_Ioc_right hfl
  symm
  refine Finset.sum_subset hsub fun m hm hmnot => ?_
  rw [Finset.mem_Ioc] at hm hmnot
  have hgt_fl : ⌊a⌋₊ < m := by omega
  have ha_lt_m : a < (m : ℝ) := (Nat.floor_lt ha0).mp hgt_fl
  have hm_le_b : (m : ℝ) ≤ b := le_trans (Nat.cast_le.mpr hm.2) (Nat.floor_le (ha0.trans hab))
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (hno m ha_lt_m hm_le_b)

/-- Bound the count of `x ∈ [1, X]` whose interval `(x, x + x^ε']` contains a higher prime power `p^k` (`k ≥ 2`). -/
private lemma card_higher_primePow_hits_le {X ε' : ℝ} (hX : 4 ≤ X) (hε0 : 0 < ε') (hε4 : ε' ≤ 1 / 4)
    (S_A : Finset ℕ)
    (hSA : ∀ x ∈ S_A, 1 ≤ x ∧ x ≤ ⌊X⌋₊ ∧
      ∃ m : ℕ, (x : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' ∧ IsPrimePow m ∧ ¬ m.Prime) :
    (S_A.card : ℝ) ≤ 4 / Real.log 2 * Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set N : ℕ := ⌊X⌋₊
  set M : ℕ := 2 * N
  set H : ℕ := ⌊X ^ (1 / 4 : ℝ)⌋₊
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hN_ge : 4 ≤ N := Nat.le_floor (by norm_cast)
  have hM_le : (M : ℝ) ≤ 2 * X := by push_cast [M]; linarith
  have hM_pos : 0 < M := by omega
  let Pset : Finset ℕ := Finset.Icc 2 (Nat.sqrt M)
  let Kset : Finset ℕ := Finset.Icc 2 (Nat.log 2 M)
  have hsub : S_A ⊆ (Pset ×ˢ Kset).biUnion (fun pk => Finset.Icc (pk.1 ^ pk.2 - H) (pk.1 ^ pk.2)) := by
    intro x hx
    rcases hSA x hx with ⟨hx1, hxN, ⟨m, hxm, hmx, hpp, hnp⟩⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk0, hpk⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hpk; subst hpk; exact hnp hp
    have hx_le_X : (x : ℝ) ≤ X := le_trans (Nat.cast_le.mpr hxN) hN_le
    have hpow_le : (x : ℝ) ^ ε' ≤ X ^ (1 / 4 : ℝ) := by
      calc (x : ℝ) ^ ε' ≤ X ^ ε' := Real.rpow_le_rpow (Nat.cast_nonneg x) hx_le_X hε0.le
        _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hε4
    have hX14_le_X : X ^ (1 / 4 : ℝ) ≤ X := by
      calc X ^ (1 / 4 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        _ = X := Real.rpow_one X
    have hm_le_M : m ≤ M := by
      have hm_lt : m ≤ N + N := by
        have h1 : (m : ℝ) ≤ (N : ℝ) + X ^ (1 / 4 : ℝ) := by
          have : (x : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hxN
          linarith
        have h2 : (m : ℝ) < (N : ℝ) + (N : ℝ) + 1 := by
          have hltN : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
          linarith
        have : m < N + N + 1 := by exact_mod_cast h2
        omega
      omega
    have hp_le : p ≤ Nat.sqrt M := by
      rw [Nat.le_sqrt]
      have hsq : p * p ≤ p ^ k := by
        rw [← sq]
        exact Nat.pow_le_pow_right hp.pos hk2
      omega
    have hk_le : k ≤ Nat.log 2 M := by
      refine Nat.le_log_of_pow_le (by norm_num) ?_
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    have hm_sub_x : m - x ≤ H := by
      have hdiff : ((m - x : ℕ) : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
        have hxm' : x ≤ m := by exact_mod_cast hxm.le
        rw [Nat.cast_sub hxm']
        linarith
      exact Nat.le_floor hdiff
    rw [Finset.mem_biUnion]
    refine ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le⟩,
      Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩, ?_⟩
    rw [Finset.mem_Icc, hpk]
    have hxm' : x ≤ m := by exact_mod_cast hxm.le
    omega
  have hcard_nat : S_A.card ≤ Nat.sqrt M * Nat.log 2 M * (H + 1) := by
    calc S_A.card ≤ ((Pset ×ˢ Kset).biUnion (fun pk => Finset.Icc (pk.1 ^ pk.2 - H) (pk.1 ^ pk.2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ pk ∈ Pset ×ˢ Kset, (Finset.Icc (pk.1 ^ pk.2 - H) (pk.1 ^ pk.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ _pk ∈ Pset ×ˢ Kset, (H + 1) := by
          refine Finset.sum_le_sum fun pk _ => ?_
          rw [Nat.card_Icc]; omega
      _ = (Pset ×ˢ Kset).card * (H + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = Pset.card * Kset.card * (H + 1) := by rw [Finset.card_product]
      _ ≤ Nat.sqrt M * Nat.log 2 M * (H + 1) := by
          have hp_c : Pset.card ≤ Nat.sqrt M := by rw [Nat.card_Icc]; omega
          have hk_c : Kset.card ≤ Nat.log 2 M := by rw [Nat.card_Icc]; omega
          gcongr
  have hsqrt_le : (Nat.sqrt M : ℝ) ≤ Real.sqrt (2 * X) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have h1 : ((Nat.sqrt M * Nat.sqrt M : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.sqrt_le M)
    push_cast at h1; nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2X_nn : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
  have hlog_le : (Nat.log 2 M : ℝ) ≤ Real.log (2 * X) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ (Nat.log 2 M) ≤ (M : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hM_pos.ne'
    have h2 : (Nat.log 2 M : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (Nat.log 2 M)) := by
      rw [Real.log_pow]
    rw [h2]
    exact Real.log_le_log (by positivity) (hpow.trans hM_le)
  have hH_le : ((H + 1 : ℕ) : ℝ) ≤ 2 * X ^ (1 / 4 : ℝ) := by
    have h1 : (H : ℝ) ≤ X ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
    have h2 : 1 ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    push_cast; linarith
  have hcard_R : (S_A.card : ℝ) ≤ (Nat.sqrt M : ℝ) * (Nat.log 2 M : ℝ) * ((H + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  have hprod1 : (Nat.sqrt M : ℝ) * (Nat.log 2 M : ℝ) ≤ Real.sqrt (2 * X) * (Real.log (2 * X) / Real.log 2) :=
    mul_le_mul hsqrt_le hlog_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hprod2 : (Nat.sqrt M : ℝ) * (Nat.log 2 M : ℝ) * ((H + 1 : ℕ) : ℝ) ≤
      Real.sqrt (2 * X) * (Real.log (2 * X) / Real.log 2) * (2 * X ^ (1 / 4 : ℝ)) :=
    mul_le_mul hprod1 hH_le (Nat.cast_nonneg _) (by positivity)
  calc (S_A.card : ℝ) ≤ (Nat.sqrt M : ℝ) * (Nat.log 2 M : ℝ) * ((H + 1 : ℕ) : ℝ) := hcard_R
    _ ≤ Real.sqrt (2 * X) * (Real.log (2 * X) / Real.log 2) * (2 * X ^ (1 / 4 : ℝ)) := hprod2
    _ = (2 / Real.log 2) * (Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ)) := by ring
    _ ≤ (4 / Real.log 2) * (Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ)) := by
        have hnn : 0 ≤ Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) := by positivity
        have : 2 / Real.log 2 ≤ 4 / Real.log 2 := div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le
        exact mul_le_mul_of_nonneg_right this hnn
    _ = 4 / Real.log 2 * Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) := by ring

private lemma tendsto_log_pow_div_rpow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun X : ℝ => (Real.log X) ^ k / X ^ a) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst hk
    refine (tendsto_rpow_neg_atTop ha).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    rw [pow_zero, one_div, Real.rpow_neg hX]
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 : Tendsto (fun X : ℝ => Real.log X / X ^ (a / (k : ℝ))) atTop (𝓝 0) := by
      have ho := isLittleO_log_rpow_atTop (div_pos ha hkpos)
      exact ho.tendsto_div_nhds_zero
    have h2 : Tendsto (fun X : ℝ => (Real.log X / X ^ (a / (k : ℝ))) ^ k) atTop (𝓝 ((0 : ℝ) ^ k)) :=
      h1.pow k
    rw [zero_pow hk] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [div_pow, ← Real.rpow_natCast (X ^ (a / (k : ℝ))) k, ← Real.rpow_mul hX.le,
      div_mul_cancel₀ a hkpos.ne']

/-- Pointwise lower bound on `f(u)` for `u ∈ (log x, log(x + 1/2)]` when `(x, x + x^ε']` has no prime powers. -/
private lemma selberg_SB_pointwise
    {X α ε' Δ δ : ℝ} (hXpos : 0 < X) (hX4 : 4 ≤ X) (hα0 : 0 < α) (hε'0 : 0 < ε')
    (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (hΔ_def : Δ = (α * X) ^ ε' / (4 * X))
    (hδ_def : δ = 1 / (2 * Real.log X)) (hlogX_pos : 0 < Real.log X)
    (hαXε2 : 2 ≤ (α * X) ^ ε')
    {x : ℕ} (hx_gt : α * X < (x : ℝ)) (hx_le_X : (x : ℝ) ≤ X) (hx_ge2 : (2 : ℝ) < (x : ℝ))
    (hno_pp : ∀ m : ℕ, (x : ℝ) < (m : ℝ) → (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' → ¬ IsPrimePow m)
    {u : ℝ} (hu1 : Real.log (x : ℝ) < u) (hu2 : u ≤ Real.log ((x : ℝ) + 1 / 2)) :
    Real.exp (-2) / (2 * X) * (α * X * Δ) ^ 2 ≤
      Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2 := by
  have heu_gt : (x : ℝ) < Real.exp u := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (x : ℝ))]; exact Real.exp_lt_exp.mpr hu1
  have heu_le : Real.exp u ≤ (x : ℝ) + 1 / 2 := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (x : ℝ) + 1 / 2)]; exact Real.exp_le_exp.mpr hu2
  have heuΔ_le : Real.exp (u + Δ) ≤ (x : ℝ) + (x : ℝ) ^ ε' := by
    rw [Real.exp_add]
    have h1 := exp_sub_one_le_two_mul hΔ0 hΔ4
    have h2 : Real.exp u * Real.exp Δ ≤ ((x : ℝ) + 1 / 2) * (1 + 2 * Δ) :=
      mul_le_mul heu_le h1 (Real.exp_pos _).le (by linarith)
    have h3 : ((x : ℝ) + 1 / 2) * (1 + 2 * Δ) ≤ (x : ℝ) + 3 / 4 + 2 * X * Δ := by nlinarith
    have h4 : 2 * X * Δ = (α * X) ^ ε' / 2 := by
      rw [hΔ_def]; field_simp [hXpos.ne']; ring
    have h5 : (α * X) ^ ε' ≤ (x : ℝ) ^ ε' := Real.rpow_le_rpow (by positivity) hx_gt.le hε'0.le
    linarith
  have hpsi_eq : Chebyshev.psi (Real.exp (u + Δ)) = Chebyshev.psi (Real.exp u) := by
    refine psi_eq_of_no_primePow (Real.exp_pos u).le (Real.exp_le_exp.mpr (by linarith)) ?_
    intro m hm1 hm2
    exact hno_pp m (heu_gt.trans hm1) (hm2.trans heuΔ_le)
  have hdiff_eq : ((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u)) = -(Real.exp (u + Δ) - Real.exp u) := by
    rw [hpsi_eq]; ring
  have hdiff_lb : α * X * Δ ≤ |((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))| := by
    rw [hdiff_eq, abs_neg, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    have h1 : Real.exp (u + Δ) - Real.exp u = Real.exp u * (Real.exp Δ - 1) := by
      rw [Real.exp_add]; ring
    rw [h1]
    have h2 : Δ ≤ Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
    calc α * X * Δ ≤ Real.exp u * Δ := by nlinarith
      _ ≤ Real.exp u * (Real.exp Δ - 1) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
  have hdiff_sq : (α * X * Δ) ^ 2 ≤ (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2 := by
    rw [← sq_abs (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u)))]
    have h := mul_self_le_mul_self (by positivity) hdiff_lb
    simpa [sq] using h
  have hexp_u_le_2X : Real.exp u ≤ 2 * X := by linarith
  have hu_le : u ≤ 2 * Real.log X := by
    have h2X_le : 2 * X ≤ X ^ (2 : ℕ) := by nlinarith
    have hu_log : u ≤ Real.log (2 * X) := by
      rw [← Real.log_exp u]; exact Real.log_le_log (Real.exp_pos u) hexp_u_le_2X
    have hlog_le : Real.log (2 * X) ≤ Real.log (X ^ (2 : ℕ)) := Real.log_le_log (by positivity) h2X_le
    rw [Real.log_pow] at hlog_le
    exact hu_log.trans (by simpa using hlog_le)
  have h2δu : 2 * δ * u ≤ 2 := by
    rw [hδ_def]
    have : 2 * (1 / (2 * Real.log X)) * u = u / Real.log X := by field_simp [hlogX_pos.ne']
    rw [this, div_le_iff₀ hlogX_pos]; linarith
  have hexp_wt : Real.exp (-2) / (2 * X) ≤ Real.exp (-(1 + 2 * δ) * u) := by
    have hsplit : Real.exp (-(1 + 2 * δ) * u) = (Real.exp u)⁻¹ * Real.exp (-(2 * δ * u)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have h1 : (2 * X)⁻¹ ≤ (Real.exp u)⁻¹ := inv_anti₀ (Real.exp_pos u) hexp_u_le_2X
    have h2 : Real.exp (-2) ≤ Real.exp (-(2 * δ * u)) := Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-2) / (2 * X) = (2 * X)⁻¹ * Real.exp (-2) := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (Real.exp u)⁻¹ * Real.exp (-(2 * δ * u)) := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  exact mul_le_mul hexp_wt hdiff_sq (by positivity) (Real.exp_pos _).le

/-- Bound the Type-B prime-power-free count `|S_B| / X` from the mean-square bound for `psiDiff Δ`. -/
private lemma selberg_SB_card_bound
    {C' X α ε' : ℝ} (hC'0 : 0 < C') (hX4 : 4 ≤ X) (hα0 : 0 < α) (hε'0 : 0 < ε')
    (hαX2 : 2 ≤ α * X) (hαXε2 : 2 ≤ (α * X) ^ ε') (hlogX_ge4 : 4 ≤ Real.log X)
    (hαXε_le : (α * X) ^ ε' ≤ X)
    (hMS_bd : ∀ Δ δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
      IntegrableOn (fun u : ℝ => Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2 ≤
        C' * Δ * (Real.log (1 / Δ + 10)) ^ 2 / δ ^ 2)
    (S_B : Finset ℕ)
    (hSB : ∀ x ∈ S_B, α * X < (x : ℝ) ∧ (x : ℝ) ≤ X ∧
      ∀ m : ℕ, (x : ℝ) < (m : ℝ) → (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' → ¬ IsPrimePow m) :
    (S_B.card : ℝ) / X ≤
      (128 * Real.exp 2 * C' / α ^ (2 + ε') * (Real.log (4 / α ^ ε' + 10) + 1) ^ 2) *
        ((Real.log X) ^ 4 / X ^ ε') := by
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  set Δ : ℝ := (α * X) ^ ε' / (4 * X)
  set δ : ℝ := 1 / (2 * Real.log X)
  have hΔ0 : 0 < Δ := by positivity
  have hΔ4 : Δ ≤ 1 / 4 := by
    dsimp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hint_ms, hms_le⟩ := hMS_bd Δ δ hΔ0 hΔ4 hδ0 hδ4
  let f : ℝ → ℝ := fun u => Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2
  have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u => by dsimp only [f]; positivity
  let I : ℕ → Set ℝ := fun x => Set.Ioc (Real.log (x : ℝ)) (Real.log ((x : ℝ) + 1 / 2))
  have hI_meas : ∀ x ∈ S_B, MeasurableSet (I x) := fun _ _ => measurableSet_Ioc
  have hI_disj : Set.PairwiseDisjoint (S_B : Set ℕ) I := by
    intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_left]
    intro u hux huy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hxyR : (x : ℝ) + 1 / 2 < (y : ℝ) := by
        have : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hlt
        linarith
      have hlog : Real.log ((x : ℝ) + 1 / 2) < Real.log (y : ℝ) := Real.log_lt_log (by positivity) hxyR
      linarith [hux.2, huy.1]
    · have hyxR : (y : ℝ) + 1 / 2 < (x : ℝ) := by
        have : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hgt
        linarith
      have hlog : Real.log ((y : ℝ) + 1 / 2) < Real.log (x : ℝ) := Real.log_lt_log (by positivity) hyxR
      linarith [hux.1, huy.2]
  have hI_sub : (⋃ x ∈ S_B, I x) ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    simp only [Set.mem_iUnion, Set.mem_Ioi] at hu ⊢
    rcases hu with ⟨x, hx, hux⟩
    have hx2 : (2 : ℝ) < (x : ℝ) := lt_of_le_of_lt hαX2 (hSB x hx).1
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
    linarith [hux.1]
  have hpiece : ∀ x ∈ S_B,
      Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2 ≤ ∫ u in I x, f u := by
    intro x hx
    rcases hSB x hx with ⟨hx_gt, hx_le_X, hno_pp⟩
    have hx_ge2 : (2 : ℝ) < (x : ℝ) := lt_of_le_of_lt hαX2 hx_gt
    have hpt_f : ∀ u ∈ I x, Real.exp (-2) / (2 * X) * (α * X * Δ) ^ 2 ≤ f u := fun u hu =>
      selberg_SB_pointwise hXpos hX4 hα0 hε'0 hΔ0 hΔ4 rfl rfl hlogX_pos hαXε2
        hx_gt hx_le_X hx_ge2 hno_pp hu.1 hu.2
    have hint_Ix : IntegrableOn f (I x) := hint_ms.mono_set ((Set.subset_iUnion₂ x hx).trans hI_sub)
    have hint_c : IntegrableOn (fun _ : ℝ => Real.exp (-2) / (2 * X) * (α * X * Δ) ^ 2) (I x) :=
      integrableOn_const (by dsimp only [I]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hmono := MeasureTheory.setIntegral_mono_on hint_c hint_Ix measurableSet_Ioc hpt_f
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
      (Real.log_le_log (by linarith) (by linarith))] at hmono
    have hlen := log_add_half_sub_log_ge (by linarith : (1 : ℝ) ≤ (x : ℝ)) hx_le_X
    calc Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2
        = (1 / (4 * X)) * (Real.exp (-2) / (2 * X) * (α * X * Δ) ^ 2) := by ring
      _ ≤ (Real.log ((x : ℝ) + 1 / 2) - Real.log (x : ℝ)) * (Real.exp (-2) / (2 * X) * (α * X * Δ) ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ ≤ ∫ u in I x, f u := hmono
  have hsum_le : (S_B.card : ℝ) * (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) ≤
      ∫ u in Set.Ioi (0 : ℝ), f u := by
    have hsum1 : (S_B.card : ℝ) * (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) ≤
        ∑ x ∈ S_B, ∫ u in I x, f u := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hpiece
    have hsum_eq : ∑ x ∈ S_B, ∫ u in I x, f u = ∫ u in ⋃ x ∈ S_B, I x, f u :=
      (MeasureTheory.integral_biUnion_finset S_B hI_meas hI_disj
        (fun x hx => hint_ms.mono_set ((Set.subset_iUnion₂ x hx).trans hI_sub))).symm
    have hsub_le : ∫ u in ⋃ x ∈ S_B, I x, f u ≤ ∫ u in Set.Ioi (0 : ℝ), f u :=
      MeasureTheory.setIntegral_mono_set hint_ms (Filter.Eventually.of_forall hf_nn)
        (Filter.Eventually.of_forall hI_sub)
    linarith
  have hcomb : (S_B.card : ℝ) * (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) ≤
      C' * Δ * (Real.log (1 / Δ + 10)) ^ 2 / δ ^ 2 := hsum_le.trans hms_le
  have hlogΔ_le : Real.log (1 / Δ + 10) ≤ (Real.log (4 / α ^ ε' + 10) + 1) * Real.log X := by
    have h1 : 1 / Δ + 10 ≤ (4 / α ^ ε' + 10) * X := by
      have hΔ_inv : 1 / Δ = 4 * X / (α * X) ^ ε' := by dsimp only [Δ]; field_simp [hXpos.ne']
      rw [hΔ_inv]
      have h1_le_Xε : 1 ≤ X ^ ε' := Real.one_le_rpow (by linarith) hε'0.le
      have hdiv : 4 * X / (α * X) ^ ε' ≤ 4 / α ^ ε' * X := by
        rw [Real.mul_rpow hα0.le hXpos.le]
        have hpos_a : 0 < α ^ ε' := by positivity
        have hpos_x : 0 < X ^ ε' := by positivity
        rw [div_le_iff₀ (mul_pos hpos_a hpos_x)]
        have : 4 / α ^ ε' * X * (α ^ ε' * X ^ ε') = 4 * X * X ^ ε' := by field_simp [hpos_a.ne']
        rw [this]; nlinarith
      linarith
    have hlog1 : Real.log (1 / Δ + 10) ≤ Real.log ((4 / α ^ ε' + 10) * X) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) hXpos.ne'] at hlog1
    have hlogc_nn : 0 ≤ Real.log (4 / α ^ ε' + 10) := Real.log_nonneg (by
      have : 0 < 4 / α ^ ε' := by positivity
      linarith)
    nlinarith
  have hcoeff_pos : 0 < Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2 := by positivity
  have hSB_le : (S_B.card : ℝ) ≤
      (C' * Δ * (Real.log (1 / Δ + 10)) ^ 2 / δ ^ 2) / (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) :=
    (le_div_iff₀ hcoeff_pos).mpr hcomb
  have hlogΔ_sq : (Real.log (1 / Δ + 10)) ^ 2 ≤ ((Real.log (4 / α ^ ε' + 10) + 1) * Real.log X) ^ 2 := by
    have hnn : 0 ≤ Real.log (1 / Δ + 10) := Real.log_nonneg (by
      have : 0 < 1 / Δ := by positivity
      linarith)
    have hm := mul_self_le_mul_self hnn hlogΔ_le
    simpa [sq] using hm
  have halg : (C' * Δ * ((Real.log (4 / α ^ ε' + 10) + 1) * Real.log X) ^ 2 / δ ^ 2) /
        (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) / X =
      (128 * Real.exp 2 * C' / α ^ (2 + ε') * (Real.log (4 / α ^ ε' + 10) + 1) ^ 2) *
        ((Real.log X) ^ 4 / X ^ ε') := by
    have hα_split : α ^ (2 + ε') = α ^ (2 : ℕ) * α ^ ε' := by
      rw [Real.rpow_add hα0, Real.rpow_two]
    have hαX_rpow : (α * X) ^ ε' = α ^ ε' * X ^ ε' := Real.mul_rpow hα0.le hXpos.le
    dsimp only [Δ, δ]
    rw [hα_split, hαX_rpow, Real.exp_neg]
    have h1 : α ^ ε' ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
    have h2 : X ^ ε' ≠ 0 := (Real.rpow_pos_of_pos hXpos _).ne'
    field_simp [hXpos.ne', hα0.ne', hlogX_pos.ne', h1, h2, (Real.exp_pos 2).ne']
    ring
  calc (S_B.card : ℝ) / X
      ≤ (C' * Δ * (Real.log (1 / Δ + 10)) ^ 2 / δ ^ 2) /
          (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) / X :=
        div_le_div_of_nonneg_right hSB_le hXpos.le
    _ ≤ (C' * Δ * ((Real.log (4 / α ^ ε' + 10) + 1) * Real.log X) ^ 2 / δ ^ 2) /
          (Real.exp (-2) / (8 * X ^ 2) * (α * X * Δ) ^ 2) / X := by gcongr
    _ = (128 * Real.exp 2 * C' / α ^ (2 + ε') * (Real.log (4 / α ^ ε' + 10) + 1) ^ 2) *
          ((Real.log X) ^ 4 / X ^ ε') := halg

/-- Main deduction: mean-square bound for `psiDiff Δ` implies Selberg's almost-all short-interval theorem. -/
theorem tail
    (h : ∃ C' : ℝ, 0 < C' ∧ ∀ Δ δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
      IntegrableOn (fun u : ℝ => Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + 2 * δ) * u) * (((Chebyshev.psi (Real.exp (u + Δ)) - Real.exp (u + Δ)) - (Chebyshev.psi (Real.exp u) - Real.exp u))) ^ 2 ≤
        C' * Δ * (Real.log (1 / Δ + 10)) ^ 2 / δ ^ 2) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) := by
  classical
  obtain ⟨C', hC'0, hMS_bd⟩ := h
  intro ε hε0
  set ε' : ℝ := min ε (1 / 4)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'4 : ε' ≤ 1 / 4 := min_le_right _ _
  rw [Metric.tendsto_atTop]
  intro η hη0
  set α : ℝ := min (η / 4) (1 / 2)
  have hα0 : 0 < α := lt_min (by positivity) (by norm_num)
  have hα_le_half : α ≤ 1 / 2 := min_le_right _ _
  have hα_le_η : α ≤ η / 4 := min_le_left _ _
  have htend_A : Tendsto (fun X : ℝ =>
      4 / Real.log 2 * Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) / X) atTop (𝓝 0) := by
    have hlog := tendsto_log_pow_div_rpow (show (0 : ℝ) < 1 / 4 by norm_num) 1
    simp only [pow_one] at hlog
    have h2 : Tendsto (fun X : ℝ => (4 * Real.sqrt 2 / Real.log 2) *
        (Real.log (2 * X) / (2 * X) ^ (1 / 4 : ℝ)) * 2 ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have hc : Tendsto (fun X : ℝ => Real.log (2 * X) / (2 * X) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
        hlog.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      simpa using (hc.const_mul (4 * Real.sqrt 2 / Real.log 2)).mul_const ((2 : ℝ) ^ (1 / 4 : ℝ))
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hX14 : X ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
    have hX12 : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX _).ne'
    have h214 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hX_split : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hX, ← Real.rpow_add hX]; norm_num
    rw [Real.sqrt_mul (by norm_num), Real.mul_rpow (by norm_num) hX.le, Real.sqrt_eq_rpow X]
    have hnum : (4 * Real.sqrt 2 / Real.log 2) * (Real.log (2 * X) / (2 ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ))) * 2 ^ (1 / 4 : ℝ)
        = 4 / Real.log 2 * (Real.sqrt 2 * X ^ (1 / 2 : ℝ)) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) /
          (X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ)) := by
      field_simp [hX14, hX12, h214]
    rw [hnum, ← hX_split]
  set K_B : ℝ := 128 * Real.exp 2 * C' / α ^ (2 + ε') * (Real.log (4 / α ^ ε' + 10) + 1) ^ 2
  have htend_B : Tendsto (fun X : ℝ => K_B * ((Real.log X) ^ 4 / X ^ ε')) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div_rpow hε'0 4).const_mul K_B
  have hev_A : ∀ᶠ X : ℝ in atTop,
      4 / Real.log 2 * Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) / X < η / 4 :=
    (tendsto_order.mp htend_A).2 (η / 4) (by positivity)
  have hev_B : ∀ᶠ X : ℝ in atTop, K_B * ((Real.log X) ^ 4 / X ^ ε') < η / 4 :=
    (tendsto_order.mp htend_B).2 (η / 4) (by positivity)
  have hev_X : ∀ᶠ X : ℝ in atTop,
      4 ≤ X ∧ 2 ≤ α * X ∧ 2 ≤ (α * X) ^ ε' ∧ Real.exp 4 ≤ X ∧ (α * X) ^ ε' ≤ X := by
    have h1 : ∀ᶠ X : ℝ in atTop, (4 : ℝ) ≤ X := eventually_ge_atTop 4
    have h2 : ∀ᶠ X : ℝ in atTop, 2 ≤ α * X := by
      filter_upwards [eventually_ge_atTop (2 / α)] with X hX
      exact (div_le_iff₀ hα0).mp hX |> fun h => by linarith
    have h3 : ∀ᶠ X : ℝ in atTop, 2 ≤ (α * X) ^ ε' := by
      filter_upwards [eventually_ge_atTop (2 ^ (1 / ε') / α)] with X hX
      have hαX : 2 ^ (1 / ε') ≤ α * X := by
        have := (div_le_iff₀ hα0).mp hX; linarith
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε')) ^ ε' := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε'0.ne', Real.rpow_one]
        _ ≤ (α * X) ^ ε' := Real.rpow_le_rpow (by positivity) hαX hε'0.le
    have h4 : ∀ᶠ X : ℝ in atTop, Real.exp 4 ≤ X := eventually_ge_atTop (Real.exp 4)
    have h5 : ∀ᶠ X : ℝ in atTop, (α * X) ^ ε' ≤ X := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
      have hαX_le : α * X ≤ X := by nlinarith
      calc (α * X) ^ ε' ≤ X ^ ε' := Real.rpow_le_rpow (by positivity) hαX_le hε'0.le
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
        _ = X := Real.rpow_one X
    filter_upwards [h1, h2, h3, h4, h5] with X h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨X₀, hX₀⟩ := (Filter.eventually_atTop).mp (hev_A.and (hev_B.and hev_X))
  refine ⟨max X₀ 4, fun X hX => ?_⟩
  obtain ⟨hA_lt, hB_lt, hX4, hαX2, hαXε2, hXexp4, hαXε_le⟩ := hX₀ X (le_trans (le_max_left _ _) hX)
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]; exact hXexp4
  set Tset : Set ℕ := {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
    ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)}
  set S_bad : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter fun x =>
    ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε')
  have hT_sub : Tset ⊆ (S_bad : Set ℕ) := by
    intro x hx
    simp only [Finset.mem_coe, S_bad, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hx.1, Nat.le_floor hx.2.1⟩, fun ⟨p, hp, hpx1, hpx2⟩ => hx.2.2 ⟨p, hp, hpx1, ?_⟩⟩
    have hx1R : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr hx.1
    have hpow : (x : ℝ) ^ ε' ≤ (x : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hx1R hε'le
    linarith
  have hncard_le : (Set.ncard Tset : ℝ) ≤ (S_bad.card : ℝ) := by
    have hnat : Set.ncard Tset ≤ S_bad.card := by
      rw [← Set.ncard_coe_finset S_bad]
      exact Set.ncard_le_ncard hT_sub S_bad.finite_toSet
    exact_mod_cast hnat
  set S₀ : Finset ℕ := S_bad.filter (fun x => (x : ℝ) ≤ α * X)
  set S_A : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter fun x =>
    ∃ m : ℕ, (x : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' ∧ IsPrimePow m ∧ ¬ m.Prime
  set S_B : Finset ℕ := S_bad.filter fun x =>
    α * X < (x : ℝ) ∧ ¬ ∃ m : ℕ, (x : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' ∧ IsPrimePow m ∧ ¬ m.Prime
  have hS_cover : S_bad ⊆ S₀ ∪ (S_A ∪ S_B) := by
    intro x hx
    by_cases h0 : (x : ℝ) ≤ α * X
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h0⟩)
    · have hgt : α * X < (x : ℝ) := lt_of_not_ge h0
      by_cases hA : ∃ m : ℕ, (x : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' ∧ IsPrimePow m ∧ ¬ m.Prime
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hA⟩))
        exact (Finset.mem_filter.mp hx).1
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hgt, hA⟩))
  have hcard_split : (S_bad.card : ℝ) ≤ (S₀.card : ℝ) + (S_A.card : ℝ) + (S_B.card : ℝ) := by
    have h1 : S_bad.card ≤ S₀.card + (S_A.card + S_B.card) :=
      (Finset.card_le_card hS_cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have : (S_bad.card : ℝ) ≤ (S₀.card : ℝ) + ((S_A.card : ℝ) + (S_B.card : ℝ)) := by exact_mod_cast h1
    linarith
  have hS0_le : (S₀.card : ℝ) / X ≤ η / 4 := by
    have hsub0 : S₀ ⊆ Finset.Icc 1 ⌊α * X⌋₊ := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx.1).1).1, Nat.le_floor hx.2⟩
    have hc0 : (S₀.card : ℝ) ≤ α * X := by
      have hnat : S₀.card ≤ ⌊α * X⌋₊ := by
        calc S₀.card ≤ (Finset.Icc 1 ⌊α * X⌋₊).card := Finset.card_le_card hsub0
          _ = ⌊α * X⌋₊ := by rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
    calc (S₀.card : ℝ) / X ≤ (α * X) / X := div_le_div_of_nonneg_right hc0 hXpos.le
      _ = α := mul_div_cancel_right₀ α hXpos.ne'
      _ ≤ η / 4 := hα_le_η
  have hSA_lt : (S_A.card : ℝ) / X < η / 4 := by
    have hSA_prop : ∀ x ∈ S_A, 1 ≤ x ∧ x ≤ ⌊X⌋₊ ∧
        ∃ m : ℕ, (x : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' ∧ IsPrimePow m ∧ ¬ m.Prime := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hI, hm⟩
      rcases Finset.mem_Icc.mp hI with ⟨h1, h2⟩
      exact ⟨h1, h2, hm⟩
    have h1 := card_higher_primePow_hits_le hX4 hε'0 hε'4 S_A hSA_prop
    have h2 : (S_A.card : ℝ) / X ≤
        4 / Real.log 2 * Real.sqrt (2 * X) * Real.log (2 * X) * X ^ (1 / 4 : ℝ) / X :=
      div_le_div_of_nonneg_right h1 hXpos.le
    linarith
  have hSB_lt : (S_B.card : ℝ) / X < η / 4 := by
    have hSB_prop : ∀ x ∈ S_B, α * X < (x : ℝ) ∧ (x : ℝ) ≤ X ∧
        ∀ m : ℕ, (x : ℝ) < (m : ℝ) → (m : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ε' → ¬ IsPrimePow m := by
      intro x hx
      have hx_f := Finset.mem_filter.mp hx
      have hx_b := Finset.mem_filter.mp hx_f.1
      have hx_i := Finset.mem_Icc.mp hx_b.1
      refine ⟨hx_f.2.1, le_trans (Nat.cast_le.mpr hx_i.2) (Nat.floor_le hXpos.le), fun m hm1 hm2 hpp => ?_⟩
      by_cases hpr : m.Prime
      · exact hx_b.2 ⟨m, hpr, hm1, hm2⟩
      · exact hx_f.2.2 ⟨m, hm1, hm2, hpp, hpr⟩
    have h1 := selberg_SB_card_bound hC'0 hX4 hα0 hε'0 hαX2 hαXε2 hlogX_ge4 hαXε_le hMS_bd S_B hSB_prop
    exact lt_of_le_of_lt h1 hB_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hdiv : (Set.ncard Tset : ℝ) / X ≤ (S₀.card : ℝ) / X + (S_A.card : ℝ) / X + (S_B.card : ℝ) / X := by
    calc (Set.ncard Tset : ℝ) / X ≤ (S_bad.card : ℝ) / X := div_le_div_of_nonneg_right hncard_le hXpos.le
      _ ≤ ((S₀.card : ℝ) + (S_A.card : ℝ) + (S_B.card : ℝ)) / X := div_le_div_of_nonneg_right hcard_split hXpos.le
      _ = (S₀.card : ℝ) / X + (S_A.card : ℝ) / X + (S_B.card : ℝ) / X := by ring
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117.main := by
  intro h₁ h₂ h₃ h₄
  exact tail (h₄ (h₃ (h₂ h₁)))
end OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R3
