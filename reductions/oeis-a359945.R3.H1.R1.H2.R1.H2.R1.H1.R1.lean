import OMAReductions.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1
/- Arithmetic, geometric and local estimates adapted from openai/math, d8a83e95, Apache-2.0. -/
namespace OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1
section
open Real NumberField IsDedekindDomain MeasureTheory Filter ProbabilityTheory
open scoped RealInnerProductSpace BigOperators Classical Topology
set_option maxHeartbeats 3200000 in
lemma gaussFields : ∃ S : Set (Σ T : Type, Field T), ∀ a, a ∈ S ↔
    let K := a.1
    letI : Field K := a.2
    ∀ [NumberField K] {A : Type} [Field A] [CharZero A] [IsAlgClosed A] [Algebra.IsAlgebraic ℚ A]
      (i : K →+* A),
    let V := HeightOneSpectrum (𝓞 K)
    let d := fun v : V => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
    let av := fun (v : V) (x : K) => (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (d v : ℝ)⁻¹
    let wt := fun v : V => (d v : ℝ) / Module.finrank ℚ K
    let P := EuclideanSpace ℝ (Fin 2)
    let R := fun X : Type => P → X → X → Prop
    let L := fun {X} (r : R X) => (∀ p, Equivalence (r p)) ∧
      (∀ {x y}, (∀ p, r p x y) → x = y) ∧ ∀ _ : X, ∀ f : P → X, ∃ x, ∀ p, r p x (f p)
    let W := fun s : Finset P => if h : s.Nonempty then Real.sqrt (2*Real.pi) *
      (∫ g, s.sup' h (fun x => ⟪g,x⟫) ∂stdGaussian P) else 0
    let log0 := fun x : ℝ => if x = 0 then (⊥ : WithBot ℝ) else ↑(Real.log x)
    let prod := fun {X Y} (r : R X) (s : R Y) (p : P) (x y : X × Y) => r p x.1 y.1 ∧ s p x.2 y.2
    ∃ (B : Type) (_ : Field B) (_ : CharZero B) (e : A →+* B) (b : ℝ → ℕ → B),
    let E := fun {ν : Type} [Finite ν] (w : ν → ℝ) => MvPolynomial.eval₂Hom e
      (fun j => b (w j) ((Countable.exists_injective_nat ν).choose j))
    let F := ∀ {X : Type} [Finite X] (r : R X), L r → (X → B) → WithBot ℝ
    let val := fun (f : F) {X} [Finite X] (r : R X) (hr : L r) (T : X → B) => (f r hr T).unbotD 0
    let good := fun (a : AbsoluteValue B ℝ) (f : F) =>
      (∀ x : ℝ, 0 < x → ∃ y, a y = x) ∧ IsNonarchimedean a ∧
      (∀ {X} [Finite X] (r : R X) (hr : L r) (T), f r hr T = ⊥ ↔ T = 0) ∧
      (∀ {X Y} [Finite X] [Finite Y] (r : R X) (hr : L r) (s : R Y) (hs : L s)
         (h : L (prod r s)) (T : X → B) (U : Y → B),
        f (prod r s) h (fun x => T x.1 * U x.2) = f r hr T + f s hs U) ∧
      (∀ {X} [Finite X] (r : R X) (hr : L r) (c : B) (T), f r hr (c • T) = log0 (a c) + f r hr T) ∧
      (∀ {X Y} [Fintype X] [Finite Y] (r : R X) (hr : L r) (s : R Y) (hs : L s)
         (T : X → B) (U : Y → B) (k : X × Y → B),
       (∃ (g : Finset P) (c : B) (z : P → X × Y → B),
         (∀ p x y, prod r s p x y → z p x = z p y) ∧ ∀ x, k x = c * ∏ p ∈ g, z p x) →
       (∀ x, a (k x) ≤ 1) → (∀ y, U y = ∑ x, T x * k (x,y)) → f s hs U ≤ f r hr T) ∧
      (∀ {X I : Type} [Finite X] [Fintype I] (r : R X) (hr : L r) (s : Finset P) (T : I → X → B),
       s.Nonempty → {p | ∃ x y, ¬ r p x y} ⊆ (s : Set P) →
       (∀ p ∈ s, ∀ i j x y, r p x y → T i x ≠ 0 → T j y ≠ 0 → i = j) →
       f r hr (∑ i,T i) = if W s = 0 then Finset.univ.sup (fun i => f r hr (T i)) else
        (log0 (∑ i, WithBot.recBotCoe 0 Real.exp ((f r hr (T i)).map ((W s)⁻¹ * ·)))).map (W s * ·)) ∧
      (∀ x n, a (b x n) = Real.exp (-x)) ∧
      (∀ {ν X : Type} [Finite ν] [Finite X] (w : ν → ℝ) (r : R X) (hr : L r) (s : Finset P),
       s.Nonempty → {p | ∃ x y, ¬ r p x y} ⊆ (s : Set P) →
       ∀ (T : X → MvPolynomial ν A) (D : Finset (ν →₀ ℕ)), (∀ x, (T x).support ⊆ D) →
       ∀ q : ν →₀ ℕ, (fun x => (T x).coeff q) ≠ 0 →
       val f r hr (fun x => e ((T x).coeff q)) - (q.sum fun j n => n * w j) ≤
       val f r hr (E w ∘ T) + W s * Real.log D.card)
    ∃ (c : AbsoluteValue B ℝ) (f : F) (Ω : V → ℝ → Type)
      (a : ∀ {v t}, Ω v t → AbsoluteValue B ℝ) (g : ∀ {v t}, Ω v t → F)
      (m : ∀ v t, (Ω v t → ℝ) →ₗ[ℝ] ℝ),
    (∀ s : Finset P, s.Nonempty → 0 ≤ W s) ∧ (∀ p, W {p} = 0) ∧
    (∀ {ν : Type} [Finite ν] (w : ν → ℝ), Function.Injective (E w)) ∧
    good c f ∧ (∀ {v t} (z : Ω v t), good (a z) (g z)) ∧
    (∀ x, c (e x) = (AbsoluteValue.trivial : AbsoluteValue A ℝ) x) ∧
    (∀ {v t}, 0 < t → ∀ z : Ω v t, ∀ x, a z (e (i x)) = av v x ^ t) ∧
    (∀ v t (x : ℝ), m v t (fun _ => x) = x) ∧
    (∀ v t (u : Ω v t → ℝ), (∀ z, 0 ≤ u z) → ∀ x, (∀ z, u z ≤ x) → 0 ≤ m v t u) ∧
    (∀ {v t} (z : Ω v t) {X} [Finite X] (r : R X) (hr : L r) (T : X → A),
       (∀ x, IsIntegral ℤ (T x)) → val (g z) r hr (e ∘ T) ≤ val f r hr (e ∘ T)) ∧
    (∀ {X} [Finite X] (r : R X) (hr : L r) (T : X → A), (∀ x, IsIntegral ℤ (T x)) →
       ∀ k : ℝ, 0 < k → let r' : R X := fun p x y => ∀ j : P, k • j = p → r j x y
       ∀ h' : L r', ((f r' h' (e ∘ T)).map (k⁻¹ * ·)).unbotD 0 = val f r hr (e ∘ T)) ∧
    (∀ v t, ∃ _ : TopologicalSpace (Ω v t), CompactSpace (Ω v t) ∧
      (∀ u : ℝ → Ω v t → ℝ, (∀ x, Continuous (u x)) → Antitone u →
       ∀ y : Ω v t → ℝ, (∃ C, ∀ z, |y z| ≤ C) → (∀ z, Tendsto (fun x => u x z) atTop (𝓝 (y z))) →
       Tendsto (fun x => m v t (u x)) atTop (𝓝 (m v t y))) ∧
      ∀ {X} [Finite X] (r : R X) (hr : L r) (T), Continuous (fun z : Ω v t => val (g z) r hr T)) ∧
    ∀ {X} [Fintype X] (r : R X) (hr : L r) (T : X → A), T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
      ∀ M : (K →+* ℂ) → ℝ, (∀ σ : A →+* ℂ, ∑ x, ‖σ (T x)‖ ≤ Real.exp (M (σ.comp i))) →
      ∀ (s : Finset V) (t : ℝ), 0 < t →
      ∑ v ∈ s, wt v * m v t (fun z => val f r hr (e ∘ T) - val (g z) r hr (e ∘ T)) ≤ t * 𝔼 σ, M σ :=
  ⟨_, fun _ => Iff.rfl⟩
end
section
open NumberField
open scoped Classical
set_option maxHeartbeats 1500000 in
lemma prismTest : ∃ P : ∀ (E : Type) [Field E] [NumberField E], ∀ p : Nat.Primes, Fact (Nat.Prime p) → Prop,
    ∀ (E : Type) [f : Field E] [n : NumberField E] (p : Nat.Primes) [hp : Fact (Nat.Prime p)], P E p hp ↔
      let OC : ValuationSubring ℂ_[p] := NormedField.valuation.valuationSubring
      let Slot := ℕ × (E →+* ℂ_[p])
      ∀ C : Prop, (∀ (R : Type) (_ring : CommRing R) (of : 𝓞 E →+* R) (ev : Slot → R →+* ℂ_[p]) (isTeich : R → Prop) (teich : ℕ → ℂ_[p] → R) (xi : ℕ → R) (eta : Slot → R) (D : ℂ_[p] → ℂ_[p]),
      (∀ (i) (x : 𝓞 E), ev i (of x) = i.2 x) →
      (∀ (i) (x : R), ‖ev i x‖ ≤ 1) →
      (isTeich 0) →
      (isTeich 1) →
      (∀ {x y}, isTeich x → isTeich y → isTeich (x * y)) →
      (∀ {x}, isTeich x → x ≠ 0 → ∀ i, ev i x ≠ 0) →
      (∀ {x} (hx : isTeich x) (s n : ℕ) (σ τ), ev (s+n, τ) x = (ev (s, σ) x) ^ (p.val ^ n)) →
      (∀ (s x), isTeich (teich s x)) →
      (∀ (s σ x), ‖x‖ ≤ 1 → ev (s, σ) (teich s x) = x) →
      (∀ (s), xi s = p.val - teich s p.val) →
      (∀ (s), xi s = ∏ σ, eta (s, σ)) →
      (∀ (s), xi s ∈ nonZeroDivisors _) →
      (∀ (i x), ev i x = 0 ↔ eta i ∣ x) →
      (∀ {i j}, i ≠ j → ev i (eta j) ≠ 0) →
      (D 0 = 0) →
      (∀ (x y), ‖D (x+y) - D x - D y‖ ≤ max ‖x‖ ‖y‖) →
      (∀ (x y), ‖D (x*y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖) →
      (∀ (i : Slot) (a b : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) (h : ‖z * D x‖ ≤ 1) (he : i.2 b = i.2 a * x), eta i ^ 2 ∣ teich i.1 z * of b - of a * (teich i.1 z * teich i.1 x + xi i.1 * teich i.1 (z * D x))) →
      (∀ [LinearOrder (E →+* ℂ_[p])] (s), Real.log ‖(discr E : ℂ_[p])‖ ≥ 2 * ∑ σ, ∑ τ ∈ Finset.univ.filter (· < σ), Real.log ‖ev (s, σ) (eta (s, τ))‖) →
      (∀ (hu : ‖(discr E : ℂ_[p])‖ = 1) (s) {σ τ} (hne : σ ≠ τ), ‖ev (s, σ) (eta (s, τ))‖ = 1) →
      (∀ (hu : ‖(discr E : ℂ_[p])‖ = 1) (s) (σ τ : E →+* ℂ_[p]) (hf : ∀ x : 𝓞 E, ‖τ x - σ x ^ p.val‖ < 1), ‖ev (s + 1, τ) (eta (s, σ))‖ = ‖(p.val : ℂ_[p])‖) →
      (∀ (m : ℕ) {A B : Type} [CommRing A] [CommRing B] (hp : (p.val : B) = 0) (c : OC →+* B) (o : 𝓞 E →+* A) (f : WittVector p B →+* A), ∃ φ : R →+* A, (∀ x, φ (of x) = o x) ∧ ∀ x, isTeich x → ∃ z : OC, φ x = f (WittVector.teichmuller p (c z)) ∧ ∀ σ, ev (0, σ) x = (z : ℂ_[p]) ^ (p.val ^ m)) →
      (∀ {A : Type} [CommRing A] (hp : IsNilpotent (p.val : A)) (f g : R →+* A) (ho : ∀ x, f (of x) = g (of x)) (ht : ∀ x, isTeich x → f x = g x), f = g) → C) → C :=
  ⟨_, fun _ _ _ _ _ => Iff.rfl⟩
end
section
open Real NumberField IsDedekindDomain MeasureTheory Filter
open scoped Matrix BigOperators Classical
open OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1
open scoped Topology
set_option maxHeartbeats 3500000 in
lemma basisFields : ∃ S : Set (Σ T : Type, Field T), ∀ z, z ∈ S ↔
    let K := z.1
    letI : Field K := z.2
    ∀ [NumberField K],
    let V := HeightOneSpectrum (𝓞 K)
    let p := fun v : V => Ideal.absNorm (v.asIdeal.under ℤ)
    let d := fun v : V => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
    let a := fun (v : V) (x : K) => (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (d v : ℝ)⁻¹
    let wt := fun v : V => (d v : ℝ) / Module.finrank ℚ K
    let J := Fin 2
    ∀ (l h : ℝ) (x : J → 𝓞 K) (A : V → Matrix J J ℤ) (w c e : V → ℝ)
      (m : ℕ) (L : Matrix (Fin m ⊕ J) J (𝓞 K)) (slot : Gal(K/ℚ) → Fin m ⊕ J),
    let b := 1/l-1/h
    let q := h/l
    let cross := fun (v : V) (u : J → K) => (A v 0 0 : K)*u 1 - A v 0 1*u 0
    let X := fun i => (x i : K)
    0 < l → l < h → x ≠ 0 →
    (∀ v, (A v).det = 1 ∧ 0 ≤ w v ∧ 0 ≤ c v ∧ e v ≤ c v) →
    (∀ v, letI : Fact (p v).Prime := ⟨Nat.absNorm_under_prime _⟩
          let y := X 0 * A v 1 1 - X 1 * A v 1 0
          y ≠ 0 ∧ ∃ f : ∃ φ : K →+* PadicAlgCl (p v), ∀ t, ‖φ t‖ = a v t,
          let r := f.choose (cross v X / y)
          ‖r‖ ≤ (p v : ℝ) ^ (-(c v / log (p v))) ∧
          ∀ D : PadicAlgCl (p v) → ℂ_[p v],
            (∀ u t, ‖D (u+t) - D u - D t‖ ≤ max ‖u‖ ‖t‖) →
            (∀ u t, ‖D (u*t) - u * D t - t * D u‖ ≤ ‖u‖ * ‖t‖) →
              ‖D r‖ ≤ (p v : ℝ) ^ (-(e v / log (p v)))) →
    (∃ ρ > b, ∀ u : J → K, u ≠ 0 →
      ρ ≤ ∑ᶠ v, wt v * (if cross v u = 0 then -w v/2 else w v/2)) →
    {v | ¬ (w v = 0 ∧ c v = 0 ∧ e v = 0)}.Finite →
    (∀ τ i, L (slot τ) i = τ (x i : K)) → (∀ i j, L (.inr i) j = 0) →
    ∀ (φ : V → Gal(K/ℚ)) (S : Finset V), (∀ v ∉ S, w v = 0) →
    ∀ᶠ d in 𝓝[<] b, ∃ z : ℝ, ∃ C > (0 : ℝ),
      ∀ R : ℝ, ∃ P : Nat.Primes, R ≤ log P.val ∧ ∃ m : ℕ, (m : ℝ) ≤ C * log P.val ∧
        ∀ B : ℝ, ∃ (y t : Fin m → ℝ) (χ : Fin m → Module.Basis J K (J → K)),
          (∀ i, 0 < y i ∧ y i < t i) ∧
          (∀ u : ℝ, 0 < u → ∃ (i : Fin m) (n : ℤ), (P.val : ℝ)^n * u ∈ Set.Ico (y i) (t i)) ∧
          (∀ i j, let r := χ i j
            r ≠ 0 ∧ (∀ (v : InfinitePlace K) k, v (r k) ≤ exp (-t i * d)) ∧
            ∀ v : V,
              (v ∈ S → ∃ o : J → K,
                (∀ k, a v (o k) ≤ exp (if k = 0 then y i * (w v / 2) else -t i * (w v / 2))) ∧
                r = ∑ k, o k • (fun j => (A v k j : K))) ∧
              (v ∉ S → (⟨p v,Nat.absNorm_under_prime _⟩ : Nat.Primes) ∉
                ((finite_log_le (log (y i / l))).toFinset \ (finite_log_le (log (t i / h))).toFinset) →
                ∀ k, a v (r k) ≤ 1) ∧
              (v ∉ S → ∃ (c : K) (g : J → K), a v c ≤ exp (2 * log (p v)) ∧
                (∀ k, a v (g k) ≤ 1) ∧ ∀ k, r k = c * L (slot (φ v)) k + g k)) ∧
          (∀ i, B ≤ y i) ∧ (∀ i, y i / t i = z) :=
  ⟨_,fun _ => Iff.rfl⟩
end
section
open NumberField IsDedekindDomain
open scoped Matrix BigOperators Classical

lemma widthFields : ∃ S : Set (Σ K : Type, Field K), ∀ a, a ∈ S ↔
    let K := a.1
    letI : Field K := a.2
    ∀ [NumberField K] (D : ℕ), 0 < D → ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
    ∃ v : HeightOneSpectrum (𝓞 K),
    letI : Fintype (𝓞 K ⧸ v.asIdeal) :=
      @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot)
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ (d : ℕ)
        (M : Matrix (Fin (m * b)) (Fin (m * b)) (𝓞 K))
        (sig : (Fin d → 𝓞 K ⧸ v.asIdeal) → Fin (m * b) → 𝓞 K),
        m * b = 2 * d ∧
        (∀ x (i : Fin (m * b)),
          Ideal.Quotient.mk v.asIdeal ((M *ᵥ sig x) i) =
            if h : i.val < d then x ⟨i.val, h⟩ else 0) ∧
        (∀ (x : Fin (m * b) → 𝓞 K) i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        (∀ i j (σ : K →+* ℂ), ‖σ (M i j : K)‖ ≤ C) ∧
        (∀ x i (σ : K →+* ℂ), ‖σ (sig x i : K)‖ ≤ C) ∧
        (𝔼 x, 𝔼 i, 𝔼 σ : K →+* ℂ, (1 + (‖σ (sig x i : K)‖ + B) ^ 2)) ≤
          Real.exp (Real.log (Fintype.card (𝓞 K ⧸ v.asIdeal)) /
            (2 * Module.finrank ℚ K) +
            (Real.log |(discr K : ℝ)| / Module.finrank ℚ K / 2 -
              Real.log (2 * Real.pi * Real.exp 1) / 2) + ε) ^ 2 :=
  ⟨_, fun _ => Iff.rfl⟩
end
section
open scoped BigOperators Classical
open Matrix Real

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma degreeFields : ∃ S : Set (Σ K : Type, Field K), ∀ z, z ∈ S ↔
    let K := z.1
    letI : Field K := z.2
    (∀ (J : Type) [Fintype J] (D : J → Type)
      [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Nonempty (D j)]
      (v : AbsoluteValue K ℝ),
      let diag := fun (r : ∀ j, D j → Kˣ) (j : J) =>
        (⟨Matrix.diagonal (fun i => (r j i : K)),
          Matrix.diagonal (fun i => ((r j i)⁻¹ : Kˣ)),
          by rw [Matrix.diagonal_mul_diagonal]; simp,
          by rw [Matrix.diagonal_mul_diagonal]; simp⟩ : GL (D j) K)
      ∀ (f : (∀ j, GL (D j) K) → ℝ),
      IsNonarchimedean v →
      Function.Surjective (fun u : Kˣ => log (v u)) →
      (∀ (A B : ∀ j, GL (D j) K) (b : J → ℝ),
        (∀ j i k, v (A j i k) ≤ exp (b j)) → f (A * B) ≤ f B + ∑ j, b j) →
      (∀ (A : ∀ j, GL (D j) K) (r m : ∀ j, D j → Kˣ),
        (∀ j i, log (v (m j i)) = log (v (r j i)) / 2) →
        f (fun j => diag m j * A j) ≤ max (f A) (f (fun j => diag r j * A j))) →
      ∀ (Γ : Type) (U : Γ → ∀ j, GL (D j) K),
      (∀ g j, (∀ i k, v (U g j i k) ≤ 1) ∧
        ∀ i k, v ((U g j)⁻¹ i k) ≤ 1) →
      (∀ B g, f (B * U g) ≤ f B) →
      ∀ (loss : J → ℝ),
      (∀ j (x : D j → D j → K) (b : ℝ),
        (∀ g, v (∑ i, ∑ k, x i k * U g j i k) ≤ exp b) →
        ∀ i k, v (x i k) ≤ exp (b + loss j)) →
      ∀ (A : ∀ j, GL (D j) K),
        f 1 + ∑ j, (log (v (GeneralLinearGroup.det (A j))) /
          Fintype.card (D j) - loss j) ≤ f A) ∧
    (∀ [CharZero K] (I : Type) [Fintype I] [DecidableEq I]
      (n : ℕ) [NeZero n] (v : AbsoluteValue K ℝ) (S : Subring K)
      (a : ℝ) (d : I → ℕ),
      let W := fun i => {m : Fin n → ℕ // ∑ k, m k = d i}
      letI : ∀ i, Fintype (W i) := fun i =>
        Fintype.subtype (Finset.Nat.antidiagonalTuple n (d i))
          (fun _ => Finset.Nat.mem_antidiagonalTuple)
      let idx := fun i (m : W i) => Finsupp.equivFunOnFinite.symm m.val
      let C := fun (G : I → GL (Fin n) K) (m l : ∀ i, W i) =>
        ∏ i, MvPolynomial.coeff (idx i (l i))
          ((idx i (m i)).prod fun k e =>
            ((∑ j, (MvPolynomial.C (G i k j) : MvPolynomial (Fin n) _) * (MvPolynomial.X j : MvPolynomial (Fin n) K)) +
              MvPolynomial.C (0 : K) : MvPolynomial (Fin n) K) ^ e)
      IsNonarchimedean v → (∀ x ∈ S, v x ≤ 1) → 0 < a →
      (∃ u ∈ S, v u = exp (-a)) →
      ∀ (p : ℕ), p.Prime → v p < 1 → ∀ (t : ℝ), 0 < t →
      ∀ (x : (∀ i, W i) → (∀ i, W i) → K) (b : ℝ),
      (∀ (G : I → GL (Fin n) K),
        (∀ i, ((∀ j k, v (G i j k) ≤ 1) ∧
          (∀ j k, v ((G i)⁻¹ j k) ≤ 1)) ∧ ∀ j k, G i j k ∈ S) →
        v (∑ m, ∑ l, x m l * C G m l) ≤ exp b) →
      ∀ m l, v (x m l) ≤
        exp (b + ∑ i, (6 * a * d i - (n * t + d i / t) * log (v p)))) :=
  ⟨_, fun _ => Iff.rfl⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma degreeSemirings : ∃ S : Set (Σ R : Type, CommSemiring R), ∀ z, z ∈ S ↔
    let R := z.1
    letI : CommSemiring R := z.2
    (∀ (n d : ℕ) (A : Matrix (Fin n) (Fin n) R),
      let W := {m : Fin n → ℕ // ∑ k, m k = d}
      let idx := fun m : W => Finsupp.equivFunOnFinite.symm m.val
      ∀ m : W, ∀ k ∈ ((idx m).prod fun i e =>
        ((∑ j, (MvPolynomial.C (A i j) : MvPolynomial (Fin n) R) * (MvPolynomial.X j : MvPolynomial (Fin n) R)) +
          (MvPolynomial.C (0 : R) : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R) ^ e).support,
        k ∈ Set.range idx) ∧
    (∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) (d : I → ℕ)
      (G : I → GL (Fin n) R) (x : I → Fin n → R),
      let W := fun i => {m : Fin n → ℕ // ∑ k, m k = d i}
      letI : ∀ i, Fintype (W i) := fun i =>
        Fintype.subtype (Finset.Nat.antidiagonalTuple n (d i))
          (fun _ => Finset.Nat.mem_antidiagonalTuple)
      let idx := fun i (m : W i) => Finsupp.equivFunOnFinite.symm m.val
      (Matrix.of (fun m l : ∀ i, W i =>
        ∏ i, MvPolynomial.coeff (idx i (l i))
          ((idx i (m i)).prod fun k e =>
            ((∑ j, (MvPolynomial.C (G i k j) : MvPolynomial (Fin n) _) * (MvPolynomial.X j : MvPolynomial (Fin n) R)) +
              MvPolynomial.C (0 : R) : MvPolynomial (Fin n) R) ^ e))) *ᵥ
        (fun m => ∏ i, ∏ j, x i j ^ (m i).val j) =
      (fun m => ∏ i, ∏ j, ((G i).val *ᵥ x i) j ^ (m i).val j)) :=
  ⟨_, fun _ => Iff.rfl⟩
end
section
open Real NumberField IsDedekindDomain Filter
open scoped Matrix BigOperators Classical

lemma movesFields : ∃ S : Set (Σ T : Type, Field T), ∀ z, z ∈ S ↔
    let K := z.1
    letI : Field K := z.2
    ∀ [NumberField K],
    let V := HeightOneSpectrum (𝓞 K)
    let p := fun v : V => Ideal.absNorm (v.asIdeal.under ℤ)
    let d := fun v : V => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
    let a := fun (v : V) (x : K) => (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (d v : ℝ)⁻¹
    let wt := fun v : V => (d v : ℝ) / Module.finrank ℚ K
    let J := Fin 2
    ∀ (l h : ℝ) (x : J → 𝓞 K) (A : V → Matrix J J ℤ) (w c e : V → ℝ)
      (m : ℕ) (L : Matrix (Fin m ⊕ J) J (𝓞 K)) (slot : Gal(K/ℚ) → Fin m ⊕ J),
    let b := 1/l-1/h
    let cross := fun (v : V) (u : J → K) => (A v 0 0 : K)*u 1 - A v 0 1*u 0
    let X := fun i => (x i : K)
    0 < l → l < h → x ≠ 0 →
    (∀ v, (A v).det = 1 ∧ 0 ≤ w v ∧ 0 ≤ c v ∧ e v ≤ c v) →
    (∀ v, letI : Fact (p v).Prime := ⟨Nat.absNorm_under_prime _⟩
          let y := X 0 * A v 1 1 - X 1 * A v 1 0
          y ≠ 0 ∧ ∃ f : ∃ φ : K →+* PadicAlgCl (p v), ∀ t, ‖φ t‖ = a v t,
          let r := f.choose (cross v X / y)
          ‖r‖ ≤ (p v : ℝ) ^ (-(c v / log (p v))) ∧
          ∀ D : PadicAlgCl (p v) → ℂ_[p v],
            (∀ u t, ‖D (u+t) - D u - D t‖ ≤ max ‖u‖ ‖t‖) →
            (∀ u t, ‖D (u*t) - u * D t - t * D u‖ ≤ ‖u‖ * ‖t‖) →
              ‖D r‖ ≤ (p v : ℝ) ^ (-(e v / log (p v)))) →
    (∃ ρ > b, ∀ u : J → K, u ≠ 0 →
      ρ ≤ ∑ᶠ v, wt v * (if cross v u = 0 then -w v/2 else w v/2)) →
    {v | ¬ (w v = 0 ∧ c v = 0 ∧ e v = 0)}.Finite →
    (∀ τ i, L (slot τ) i = τ (x i : K)) → (∀ i j, L (.inr i) j = 0) →
    let C := (Fin m ⊕ J) ⊕ J
    let I := C ⊕ C
    let Q : Matrix C C (𝓞 K) := Matrix.fromBlocks 1 (-L) 0 1
    let F := fun v : V => (Matrix.fromBlocks 1 (-L) 0
      ((A v).map fun z => (z : 𝓞 K)) : Matrix C C (𝓞 K))
    let Xi := fun σ : K →+* ℂ =>
      let T := L.map fun z => σ (z : K)
      (1 + Tᴴ * T : Matrix J J ℂ)
    let j0 := 𝔼 σ : K →+* ℂ, log ‖(Xi σ).det‖ / 2
    let fee := fun v : V => 𝔼 σ : K →+* ℂ,
      let α : J → ℂ := fun i => A v 0 i
      log ‖(Xi σ).det‖ / 4 + log ‖(α ᵥ* (Xi σ)⁻¹) ⬝ᵥ α‖ / 2
    (∀ U t : ℝ, 0 ≤ t → t ≤ U → ∀ ω : ℝ,
      let M : Matrix I I (𝓞 K) := Matrix.fromBlocks Q 0 0 1
      let H : I → ℝ := Sum.elim
        (Sum.elim (fun _ : Fin m ⊕ J => U) (fun _ : J => t)) (fun _ => 0)
      ∃ (len : (K →+* ℂ) → I → ℝ)
        (lo : (K →+* ℂ) → Matrix I I ℂ) (rank : I → ℕ),
        (∀ σ i, lo σ i i = 1) ∧
        (∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ H i ≤ H j) ∧
        (∀ σ i, ∑ j, ‖(lo σ * M.map (fun z => σ (z : K))) i j‖ ^ 2 *
          exp (2 * (Sum.elim (fun _ : C => (0 : ℝ)) (fun _ : C => ω) j))
            ≤ exp (2 * len σ i)) ∧
        (∀ σ, ∑ i, len σ i =
          ∑ j : I, Sum.elim (fun _ : C => (0 : ℝ)) (fun _ : C => ω) j) ∧
        (∑ i, H i * ∑ σ, len σ i) = (U - t) * Module.finrank ℚ K * j0) ∧
    (∀ (U t : ℝ) (v : V) (ε : ℝ),
      0 ≤ t - w v / 2 → t + w v / 2 ≤ U → 0 < ε →
      ∀ᶠ D : ℕ in atTop,
      let M : Matrix I I (𝓞 K) := Matrix.fromBlocks (F v) (F v) 0 1
      let H : I → ℝ := Sum.elim
        (Sum.elim (fun _ : Fin m ⊕ J => U) ![t + w v / 2, t - w v / 2]) (fun _ => 0)
      ∃ (len : (K →+* ℂ) → I → ℝ)
        (lo : (K →+* ℂ) → Matrix I I ℂ) (rank : I → ℕ),
        (∀ σ i, lo σ i i = 1) ∧
        (∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ H i ≤ H j) ∧
        (∀ σ i, ∑ j, ‖(lo σ * M.map (fun z => σ (z : K))) i j‖ ^ 2 *
          exp (2 * (Sum.elim (fun _ : C => (0 : ℝ)) (fun _ : C => (-2 * log D)) j))
            ≤ exp (2 * len σ i)) ∧
        (∀ σ, ∑ i, len σ i =
          ∑ j : I, Sum.elim (fun _ : C => (0 : ℝ)) (fun _ : C => (-2 * log D)) j) ∧
        (∑ i, H i * ∑ σ, len σ i) ≤ (U - t) * Module.finrank ℚ K * j0 +
          Module.finrank ℚ K * w v * fee v + ε) ∧
    (∀ U t ε : ℝ, 0 ≤ t → t ≤ U → 0 < ε →
      ∃ N : ℕ, 0 < N ∧ ∃ A' : Matrix J (Fin m ⊕ J) (𝓞 K),
      ∃ T : Matrix C C (𝓞 K), IsUnit T ∧
      (∀ i : J, T (.inr i) = (N : 𝓞 K) • Q (.inr i) +
        ∑ j : Fin m ⊕ J, A' i j • Q (.inl j)) ∧
      ∀ ω : ℝ,
      let M : Matrix I I (𝓞 K) := Matrix.fromBlocks T 0 0 1
      let H : I → ℝ := Sum.elim
        (Sum.elim (fun _ : Fin m ⊕ J => -U) (fun _ : J => -t)) (fun _ => 0)
      ∃ (len : (K →+* ℂ) → I → ℝ)
        (lo : (K →+* ℂ) → Matrix I I ℂ) (rank : I → ℕ),
        (∀ σ i, lo σ i i = 1) ∧
        (∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ H i ≤ H j) ∧
        (∀ σ i, ∑ j, ‖(lo σ * M.map (fun z => σ (z : K))) i j‖ ^ 2 *
          exp (2 * (Sum.elim (fun _ : C => (0 : ℝ)) (fun _ : C => ω) j))
            ≤ exp (2 * len σ i)) ∧
        (∀ σ, ∑ i, len σ i =
          ∑ j : I, Sum.elim (fun _ : C => (0 : ℝ)) (fun _ : C => ω) j) ∧
        (∑ i, H i * ∑ σ, len σ i) ≤
          (U - t) * Module.finrank ℚ K * (2 * log N - j0) + ε) :=
  ⟨_, fun _ => Iff.rfl⟩
end

open Real Filter OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1
def H1 : Prop :=
  (∀(K:Subfield ℂ)[NumberField K],Complex.I∈K→
  let P:=EuclideanSpace ℝ (Fin 2)
  let R:=fun (A X:Type)=>A→X→X→Prop
  let L:=fun {A X}(r:R A X)=>(∀a,Equivalence (r a))∧(∀x y,(∀a,r a x y)→x=y)∧∀ _:X,∀f:A→X,∃x,∀a,r a x (f a)
  let D:=fun {A X}(r:R A X)=>Finite X∧Nonempty X∧L r
  ∃v:∀{X},R P X→(X→ℂ)→ℝ,
  (∀{X}(r:R P X),D r→v r 0=0∧∀t,0≤v r t)∧
  (∀{X Y}(r:R P X)(s:R P Y),D r→D s→∀(t:X→ℂ)(a:Finset P)(c:ℂ)(f:P→X→Y→ℂ),
  (∀i x y z w,r i x y→s i z w→f i x z=f i y w)→v s (fun y=>∑ᶠ x,t x*(c*∏i∈a,f i x y))≤v r t)∧
  (∀{I}[Fintype I]{X:I→Type}(r:∀i,R P (X i)),(∀i,D (r i))→∀t:(∀i,X i→ℂ),v (X:=∀i,X i) (fun p x y=>∀i,r i p (x i) (y i)) (fun x=>∏i,t i (x i))=∏i,v (r i) (t i))∧
  (∀s:Finset P,∃c:ℝ,0≤c∧∀{X}(r:R P X),D r→(∀a x y,¬r a x y→a∈s)→∀{I:Type}[Fintype I][Nonempty I](t:I→X→ℂ),∃i,v r (∑i,t i)≤v r (t i)*2^(c*logb 2 (Nat.card I)))∧
  (∀a b:P,let S:Finset P:={a,b};logb 2 (v (X:=S→Bool) (fun p x y=>∀i,p=i.val→x i=y i) (fun x=>if ∀i j,x i=x j then 1 else 0))=dist a b)∧
  (∀{A X}(r:R A X),D r→∀t:X→ℂ,let f:=fun p:A→P=>logb 2 (v (fun i x y=>∀j,p j=i→ r j x y) t);
  ∀p q(a b:ℝ),0≤a→0≤b→f (a•p+b•q)≤a*f p+b*f q)∧
  ∀{X}[Fintype X](r:R P X),D r→∀t:X→K,t≠0→(∀x,IsIntegral ℤ (t x))→∀(a:(K→+*ℂ)→ℝ)(b d:ℝ),0<d→(∑i,(a i+b))<0→
   ¬∀ᶠ n:ℕ in atTop,
  let F:=Fin n→X;let C:=fun E:F→K=>v (X:=F) (fun i x y=>∀j,r i (x j) (y j)) (fun x=>↑((∏j,t (x j))-E x))≤exp (n*(log (v r (K.subtype∘t))-d));
  (∀i:K→+*ℂ,∃E,C E∧‖WithLp.toLp 2 (i∘E)‖≤exp (n*a i))∧∃E,C E∧∃(k:ℤ)(m:ℕ),Odd m∧(2:ℝ)^(-k)≤exp (n*b)∧∀x,IsIntegral ℤ (E x*2^(-k)*m)) → (∀ (K : Type) [f : Field K], (⟨K,f⟩ : Σ T : Type, Field T) ∈ gaussFields.choose)
def H2 : Prop :=
  (∀ (K : Type) [f : Field K] [NumberField K] [IsGalois ℚ K], ∀ p : Nat.Primes, prismTest.choose K p ⟨p.prop⟩)
def H3 : Prop :=
  ((∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, |(∑ p∈(finite_log_le x).toFinset,log p.val)-exp x|≤exp (x-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∀y:ℝ,x≤y→∀s:Finset Nat.Primes, (∀p:Nat.Primes,x<log p.val→log p.val<y→p∈s)→ (∀p∈s,x≤log p.val∧log p.val≤y)→ |(∑ p∈s,log p.val/p.val)-(y-x)|≤exp (-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∃p:Nat.Primes,x<log p.val∧log p.val<x+exp (-c*√x))) → ((∀ (K : Type) [f : Field K] [NumberField K], (⟨K,f⟩ : Σ T : Type, Field T) ∈ basisFields.choose) ∧
    (∀ (K : Type) [f : Field K], (⟨K, f⟩ : Σ T : Type, Field T) ∈ widthFields.choose) ∧
    ((∀ (K : Type) [f : Field K], (⟨K, f⟩ : Σ T : Type, Field T) ∈ degreeFields.choose) ∧
(∀ (R : Type) [s : CommSemiring R], (⟨R, s⟩ : Σ T : Type, CommSemiring T) ∈ degreeSemirings.choose)) ∧
    (∀ (K : Type) [f : Field K], (⟨K, f⟩ : Σ T : Type, Field T) ∈ movesFields.choose))
def H4 : Prop :=
  (∀ (K : Type) [f : Field K], (⟨K,f⟩ : Σ T : Type, Field T) ∈ gaussFields.choose) → (∀ (K : Type) [f : Field K] [NumberField K] [IsGalois ℚ K], ∀ p : Nat.Primes, prismTest.choose K p ⟨p.prop⟩) → ((∀ (K : Type) [f : Field K] [NumberField K], (⟨K,f⟩ : Σ T : Type, Field T) ∈ basisFields.choose) ∧
    (∀ (K : Type) [f : Field K], (⟨K, f⟩ : Σ T : Type, Field T) ∈ widthFields.choose) ∧
    ((∀ (K : Type) [f : Field K], (⟨K, f⟩ : Σ T : Type, Field T) ∈ degreeFields.choose) ∧
(∀ (R : Type) [s : CommSemiring R], (⟨R, s⟩ : Σ T : Type, CommSemiring T) ∈ degreeSemirings.choose)) ∧
    (∀ (K : Type) [f : Field K], (⟨K, f⟩ : Σ T : Type, Field T) ∈ movesFields.choose)) → ((∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, |(∑ p∈(finite_log_le x).toFinset,log p.val)-exp x|≤exp (x-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∀y:ℝ,x≤y→∀s:Finset Nat.Primes, (∀p:Nat.Primes,x<log p.val→log p.val<y→p∈s)→ (∀p∈s,x≤log p.val∧log p.val≤y)→ |(∑ p∈s,log p.val/p.val)-(y-x)|≤exp (-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∃p:Nat.Primes,x<log p.val∧log p.val<x+exp (-c*√x))) → (∀ z ∈ spectralPairs.choose, z.1 ≤ z.2)
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b c d h p
  exact d (a h) b (c p) p
end OMA.R_oeis_a359945_R3_H1_R1_H2_R1_H2_R1_H1_R1

namespace Matrix
end Matrix
namespace MvPolynomial
end MvPolynomial
namespace NumberField
end NumberField
namespace OAI.Combinatorics
end OAI.Combinatorics
namespace aa.c2.Witt
end aa.c2.Witt
namespace aa.af.Asymptotic
end aa.af.Asymptotic
namespace aa.af.oB
end aa.af.oB
namespace aa.af.wR
end aa.af.wR
namespace aa.af.bP
end aa.af.bP
namespace aa.af.bP.Bm
end aa.af.bP.Bm
namespace aa.af.bP.o3
end aa.af.bP.o3
namespace aa.af.bP.ji
end aa.af.bP.ji
namespace aa.af.Cone
end aa.af.Cone
namespace aa.af.Cone.Body
end aa.af.Cone.Body
namespace aa.af.Degree
end aa.af.Degree
namespace aa.af.Degree.cw
end aa.af.Degree.cw
namespace aa.af.Gauss
end aa.af.Gauss
namespace aa.af.cI
end aa.af.cI
namespace aa.af.cI.lO
end aa.af.cI.lO
namespace aa.af.cI.i5
end aa.af.cI.i5
namespace aa.af.cI.Over
end aa.af.cI.Over
namespace aa.af.aU
end aa.af.aU
namespace aa.af.aU.fZ
end aa.af.aU.fZ
namespace aa.af.aU.fZ.aA
end aa.af.aU.fZ.aA
namespace aa.af.aU.Construction
end aa.af.aU.Construction
namespace aa.af.aU.G
end aa.af.aU.G
namespace aa.af.aU.H
end aa.af.aU.H
namespace aa.af.aU.Saturation
end aa.af.aU.Saturation
namespace aa.af.cE
end aa.af.cE
namespace aa.af.aG
end aa.af.aG
namespace aa.af.aG.aO
end aa.af.aG.aO
namespace aa.af.aG.Internal.Ctx
end aa.af.aG.Internal.Ctx
namespace aa.af.aG.Internal.ab
end aa.af.aG.Internal.ab
namespace aa.af.aG.Internal.ah
end aa.af.aG.Internal.ah
namespace aa.af.aG.Internal.Saturation
end aa.af.aG.Internal.Saturation
namespace aa.af.aG.Internal.aj
end aa.af.aG.Internal.aj
namespace aa.af.aG.ab
end aa.af.aG.ab
namespace aa.af.aG.ah
end aa.af.aG.ah
namespace aa.af.aG.eE
end aa.af.aG.eE
namespace aa.af.aG.aj
end aa.af.aG.aj
namespace aa.af.Profile
end aa.af.Profile
namespace aa.af.aR
end aa.af.aR
namespace aa.af.aR.oI
end aa.af.aR.oI
namespace aa.af.Seed
end aa.af.Seed
namespace aa.af.ef
end aa.af.ef
namespace aa.af.Spectral
end aa.af.Spectral
namespace aa.af.pE.Cell
end aa.af.pE.Cell
namespace aa.af.pE.Eval
end aa.af.pE.Eval
namespace aa.af.Weighted
end aa.af.Weighted
namespace aa.af.a1
end aa.af.a1
namespace aa.bz
end aa.bz
namespace aa.bz.g3.sG
end aa.bz.g3.sG
namespace aa.aK
end aa.aK
namespace aa.aK.Arith
end aa.aK.Arith
namespace aa.aK.Arith.Gauge
end aa.aK.Arith.Gauge
namespace aa.aK.Eg
end aa.aK.Eg
namespace aa.aK.Dz.Score
end aa.aK.Dz.Score
namespace aa.aK.tq
end aa.aK.tq
namespace aa.aK.Tensor
end aa.aK.Tensor
namespace aa.aK.Tensor.Flat
end aa.aK.Tensor.Flat
section
section
section
section
open _root_.NumberField
open scoped Classical
namespace aa.aK.Arith
variable {K L : Type*}
variable [Field K]
variable [NumberField K]
variable [Field L]
variable [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace aC
private lemma z2 {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
lemma __pp1 : type_of% @z2 := @z2
end aC
end aa.aK.Arith
end
end
end
end
section
section
section
section
open _root_.NumberField
open scoped Classical
namespace aa.aK.Arith
variable {K L : Type*}
variable [Field K]
variable [NumberField K]
variable [Field L]
variable [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
lemma Db {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
end aa.aK.Arith
end
end
end
end
section
section
section
section
open _root_.NumberField
open scoped Classical
namespace aa.aK.Arith
variable {K L : Type*}
variable [Field K]
variable [NumberField K]
variable [Field L]
variable [NumberField L]
namespace d9
variable (p : ℕ)
variable [Fact p.Prime]
variable {F : Type*}
variable [NormedField F]
variable [NormedAlgebra ℚ_[p] F]
variable [IsUltrametricDist F]
variable {p}
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma SE (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
end d9
end aa.aK.Arith
end
end
end
end
section
section
section
section
open Real Filter
open scoped Classical
namespace aa.af.gA
lemma finite_log_le (x : ℝ) : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊exp x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p (hp : log p.val ≤ x)
  exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)
end aa.af.gA
end
end
end
end
section
section
section
namespace aa.aK.Arith
section
lemma YI (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
end
end aa.aK.Arith
end
end
end
section
section
section
namespace aa.aK.Arith
namespace Emb
open Filter Topology
open scoped BigOperators
section
variable {E F A : Type*}
variable [Field E]
variable [Field F]
variable [Field A]
lemma amJ [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
end
end Emb
end aa.aK.Arith
end
end
end
section
section
section
namespace aa.aK.Arith
namespace Emb
open Filter Topology
open scoped BigOperators
section
variable {E F A : Type*}
variable [Field E]
variable [Field F]
variable [Field A]
variable [NumberField E]
variable [NumberField F]
variable [CharZero A]
variable [IsAlgClosed A]
lemma aur (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have aIO (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact amJ σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, aIO, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
end Emb
end aa.aK.Arith
end
end
end
section
section
section
namespace aa.aK
open MeasureTheory ProbabilityTheory Real Set
section
lemma ajq :
    √(2 * π) * (∫ x : ℝ, |x| ∂(gaussianReal 0 1)) = 2 := by
  have e6 : (∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2)) = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Real.Gamma_one] at h
    simpa only [neg_mul] using h
  have aJU : (∫ x : ℝ, |x| * exp (-(1 / 2) * x ^ 2)) = 2 := by
    have h := integral_comp_abs (f := fun x : ℝ ↦ x * exp (-(1 / 2) * x ^ 2))
    change (∫ x : ℝ, |x| * exp (-(1 / 2) * |x| ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x * exp (-(1 / 2) * x ^ 2) at h
    simpa only [sq_abs, e6, mul_one] using h
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  convert aJU using 1
  congr 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  congr 2
  ring
end
end aa.aK
end
end
end
section
section
section
section
namespace aa.aK.Tensor.Flat
open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
namespace f9
lemma avJ (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]
end f9
end aa.aK.Tensor.Flat
end
end
end
end
section
section
section
section
namespace aa.af.Cone
open MeasureTheory ProbabilityTheory
open Filter Topology
open _root_.aa.aK.Tensor.Flat
open scoped RealInnerProductSpace Classical
private lemma Bc (u : ℝ) : HasDerivAt (fun x => √(1+x^2)) (u / √(1+u^2)) u := by
    convert (((hasDerivAt_id' u).fun_pow 2).const_add 1).sqrt (by positivity) using 1
    norm_num
    field_simp
lemma __pp2 : type_of% @Bc := @Bc
end aa.af.Cone
end
end
end
end
section
section
section
section
namespace aa.af.Cone.Proof
open _root_.aa.af.Cone.Body _root_.aa.bz _root_.aa.aK.Tensor
open scoped Classical
open MeasureTheory Filter Topology
variable {r : ℝ}
private lemma Cl {c u u' v v' : ℝ} (h : u ≤ max c u') (k : v ≤ max c v') :
    max c (max u v) ≤ max c (max u' v') :=
  max_le (le_max_left ..) (max_le
    (h.trans (max_le_max le_rfl (le_max_left ..)))
    (k.trans (max_le_max le_rfl (le_max_right ..))))
lemma __pp3 : type_of% @Cl := @Cl
end aa.af.Cone.Proof
end
end
end
end
section
section
section
namespace aa.af.Gauss
open _root_.aa.bz _root_.aa.aK.Tensor Filter Topology
lemma JX (d : ℝ) (h : 0 ≤ d) :
    Tendsto (fun n : ℕ => Real.log (n*d + 1) / n) atTop (𝓝 0) := by
  rcases h.eq_or_lt with h | h
  · subst d; simp
  have hd : Tendsto (fun n : ℕ => n*d + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const h)
  simpa only [Function.comp_def, pow_one, mul_add, mul_one, add_neg_cancel_right,
      mul_comm _ d, inv_mul_cancel_left₀ h.ne'] using
    (Real.tendsto_pow_log_div_mul_add_atTop d⁻¹ (-d⁻¹) 1 (inv_ne_zero h.ne')).comp hd
end aa.af.Gauss
end
end
end
section
section
section
namespace aa.af.Gauss
open _root_.aa.bz _root_.aa.aK.Tensor Filter Topology
lemma auU {a b d : ℝ} (hd : 0 ≤ d) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * a ≤ n * b + c * Real.log (n*d + 1)) : a ≤ b := by
  have h' := tendsto_const_nhds (x := b) |>.add ((JX d hd).const_mul c)
  rw [mul_zero, add_zero] at h'
  apply ge_of_tendsto h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  apply (h n hn).trans
  rw [mul_add, mul_left_comm (n:ℝ) c, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
end aa.af.Gauss
end
end
end
section
section
section
section
namespace aa.af.Cone.Proof
open _root_.aa.af.Cone.Body _root_.aa.bz _root_.aa.aK.Tensor
open scoped Classical
variable {X Y Z : Type}
lemma V6 {M : Type*} [AddCommMonoid M] (aL : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M} {d : ι → ℝ}
    (h : ∀ i c, aL (b+c + v i) ≤ aL (b+c) + d i) :
    aL (b + ∑ i, v i) ≤ aL b + ∑ i, d i := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (v i),← add_assoc,
      add_comm (d i),← add_assoc]
    exact (h i _).trans (add_le_add ih le_rfl)
end aa.af.Cone.Proof
end
end
end
end
section
section
section
section
namespace aa.af.Cone.Proof
open _root_.aa.af.Cone.Body _root_.aa.bz _root_.aa.aK.Tensor
open scoped Classical
variable {X Y Z : Type}
lemma KT {M : Type*} [AddCommMonoid M] (aL : M → ℝ)
    (b : M) {ι : Type*} [Fintype ι] {v : ι → M}
    (h : ∀ i c, aL (b+c + v i) ≤ aL (b+c)) :
    aL (b + ∑ i, v i) ≤ aL b := by
  simpa using V6 aL b (v := v) (d := fun _ => 0)
    (fun i c => by simpa using h i c)
end aa.af.Cone.Proof
end
end
end
end
section
section
section
section
namespace aa.af.Cone
open _root_.aa.af.Cone.Body _root_.aa.bz Filter
open scoped Classical Topology
lemma Jv {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hb : atTop.IsBoundedUnder (· ≤ ·) f) : Antitone f := by
  intro x y eJ
  rcases eJ.eq_or_lt with rfl | h
  · exact le_rfl
  obtain ⟨M,hM⟩ := hb
  change ∀ᶠ z in atTop, f z ≤ M at hM
  have aKI : Tendsto (fun z : ℝ => z-y) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hq : (f y - f x)/(y-x) ≤ 0 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := M - f y)).div_atTop aKI)
    filter_upwards [hM, eventually_gt_atTop y] with z hz hyz
    exact (hf.slope_mono_adjacent trivial trivial h hyz).trans <|
      div_le_div_of_nonneg_right (sub_le_sub_right hz _) (sub_nonneg.mpr hyz.le)
  rwa [div_le_iff₀ (sub_pos.mpr h), zero_mul, sub_nonpos] at hq
end aa.af.Cone
end
end
end
end
section
section
section
section
namespace aa.af.Cone.Proof
open _root_.aa.af.Cone.Body _root_.aa.bz _root_.aa.aK.Tensor
open scoped Classical
open Filter
variable {n : ℕ}
variable {X : Type}
variable [Fintype X]
lemma aip {Z : Type} [Finite Z] [Nonempty Z]
    {e : Z → Fin n → X} (he : Function.Injective e)
    (c : X → ℝ) {d B : ℝ} (hc : ∑ x, Real.exp (-c x) ≤ Real.exp d)
    (h : ∀ z, ∑ i, c (e z i) ≤ B) :
    Real.log (Nat.card Z) ≤ B + n * d := by
  let := Fintype.ofFinite Z
  let W (w : Fin n → X) := ∏ i, Real.exp (-c (w i))
  have hw : ∑ w, W w ≤ Real.exp d ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hc n)
    exact le_of_eq (by simpa [W] using
      (Fintype.prod_sum (fun (_ : Fin n) x => Real.exp (-c x))).symm)
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos),Real.exp_add,Real.exp_nat_mul,
    ← div_le_iff₀' (Real.exp_pos B), div_eq_mul_inv,← Real.exp_neg]
  calc
    _ = ∑ _z : Z, Real.exp (-B) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ z, W (e z) := by
      refine Finset.sum_le_sum (fun z _ => ?_)
      unfold W
      rw [← Real.exp_sum,Finset.sum_neg_distrib]
      exact Real.exp_le_exp.mpr (neg_le_neg (h z))
    _ = ∑ w ∈ Finset.univ.image e, W w := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ w, W w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))
    _ ≤ _ := hw
end aa.af.Cone.Proof
end
end
end
end
section
section
section
namespace OAI.SetTheory
open Filter Set
lemma C9 {ι : Type*} (u : Ultrafilter ι) :
    ¬ CountableInterFilter u.toFilter ↔ ∃ f : ι → ℕ, Tendsto f u atTop := by
  classical
  constructor
  · intro hu
    by_contra hn
    apply hu
    constructor
    intro S hS kw
    by_contra h
    let := hS.toEncodable
    have aij (x : ι) (hx : x ∉ ⋂₀ S) : ∃ s : S, x ∉ s.val := by
      by_contra! hall
      exact hx (mem_sInter.mpr fun s hs => hall ⟨s, hs⟩)
    let f (x : ι) := if hx : x ∉ ⋂₀ S then Encodable.encode (aij x hx).choose else 0
    apply hn
    refine ⟨f, tendsto_atTop.mpr fun n => ?_⟩
    have k2 : {s : S | Encodable.encode s < n}.Finite :=
      (finite_lt_nat n).preimage Encodable.encode_injective.injOn
    have he : ∀ᶠ x in u, ∀ s : S, Encodable.encode s < n → x ∈ s.val :=
      (eventually_all_finite k2).mpr fun s _ => kw s.val s.property
    have nY : ∀ᶠ x in u, x ∉ ⋂₀ S := Ultrafilter.eventually_not.mpr h
    filter_upwards [he, nY] with x he hx
    simp only [f, dif_pos hx]
    exact le_of_not_gt fun g5 => (aij x hx).choose_spec (he _ g5)
  · rintro ⟨f, hf⟩ h
    let := h
    have he : ∀ᶠ x in u, ∀ n : ℕ, n ≤ f x :=
      eventually_countable_forall.mpr (tendsto_atTop.mp hf)
    obtain ⟨x, hx⟩ := he.exists
    exact Nat.not_succ_le_self _ (hx (f x + 1))
end OAI.SetTheory
end
end
end
section
section
section
section
namespace aa.af.aG.Internal
open _root_.aa.af.Cone Filter
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {C : ι → Type}
variable [∀ i, Finite (C i)]
variable [∀ i, Nonempty (C i)]
variable {D : ι → Type}
variable [∀ i, Finite (D i)]
variable [∀ i, Nonempty (D i)]
variable {E : ι → Type}
variable [∀ i, Finite (E i)]
variable [∀ i, Nonempty (E i)]
variable {f : ∀ i, D i → C i}
variable {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i}
variable {y : ∀ i, C i → Y i}
private lemma Ak (s : ι → ℝ) (p : ι → ℝ → Prop)
    (h : ∀ t : ι → ℝ, s ≤ t → ∀ᶠ i in u, p i (t i)) :
    ∀ᶠ i in u, ∀ t, s i ≤ t → p i t := by
  have : ∀ i, ∃ t, s i ≤ t ∧ (p i t → ∀ t, s i ≤ t → p i t) := by
    intro i
    by_cases k : ∀ t, s i ≤ t → p i t
    · exact ⟨s i, le_rfl, fun _ => k⟩
    · push Not at k
      obtain ⟨t,sT,ht⟩ := k
      exact ⟨t,sT,fun h => (ht h).elim⟩
  choose t sT ht using this
  exact (h t sT).mono ht
lemma __pp4 : type_of% @Ak := @Ak
end aa.af.aG.Internal
end
end
end
end
section
section
section
section
namespace aa.af.aG.Internal
open _root_.aa.af.Cone Filter
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {C : ι → Type}
variable [∀ i, Finite (C i)]
variable [∀ i, Nonempty (C i)]
variable {D : ι → Type}
variable [∀ i, Finite (D i)]
variable [∀ i, Nonempty (D i)]
variable {E : ι → Type}
variable [∀ i, Finite (E i)]
variable [∀ i, Nonempty (E i)]
variable {f : ∀ i, D i → C i}
variable {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i}
variable {y : ∀ i, C i → Y i}
private lemma FL (g : ℝ → ℝ)
    (h : ∀ t, 0 ≤ t → 2 * g t ≤ g (t+t)) (hz : g 0 ≤ 0)
    {c : ℝ} (k : ∀ᶠ t in atTop, g t ≤ c)
    {t : ℝ} (ht : 0 ≤ t) : g t ≤ 0 := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hz
  by_contra! hg
  have hp : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn,gT⟩ := (((hp.atTop_mul_const ht).eventually k).and
    ((hp.atTop_mul_const hg).eventually (eventually_gt_atTop c))).exists
  refine gT.not_ge (le_trans ?_ hn)
  change 2^n * g t ≤ g (2^n * t)
  clear hn gT
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc, two_mul (2^n * t)]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (h _ (by positivity))
lemma __pp5 : type_of% @FL := @FL
end aa.af.aG.Internal
end
end
end
end
section
section
section
section
namespace aa.af.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal
variable {a b : ℝ}
lemma vA : MeasurableEmbedding exp :=
  continuous_exp.measurableEmbedding exp_injective
end aa.af.Profile
end
end
end
end
section
section
section
section
namespace aa.af.Profile
open MeasureTheory Set Filter Real
open scoped ENNReal
variable {a b : ℝ}
lemma Iy (ha : 0 < a) : MeasurableEmbedding (fun r => a * r) :=
  (continuous_const.mul continuous_id').measurableEmbedding
    (fun _ _ e => mul_left_cancel₀ ha.ne' e)
end aa.af.Profile
end
end
end
end
section
section
section
section
namespace aa.af.Profile
open _root_.aa.af.Cone
variable {f g h f' g' h' : ℝ → ℝ}
lemma M7 {r : ℝ} (hr : 0 ≤ r) (h : ∀ r, 0 < r → f r ≤ g r) : r * f r ≤ r * g r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le
end aa.af.Profile
end
end
end
end
section
section
section
namespace aa.af
section
open Real Filter Topology
variable {d d' s s' t : ℝ}
private lemma aux (hd : 0 < d) (hs : 0 < s) : exp (-s / d) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)
lemma __pp6 : type_of% @aux := @aux
end
end aa.af
end
end
end
section
section
section
namespace aa.af
section
open Real Filter Topology
variable {d d' s s' t : ℝ}
private lemma qT (hd : 0 < d) (hs : 0 < s) :
    0 ≤ -log (1 - exp (-s / d)) :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (aux hd hs).le) (sub_le_self _ (exp_pos _).le))
lemma __pp7 : type_of% @qT := @qT
end
end aa.af
end
end
end
section
section
section
section
namespace aa.af.aG.Internal
open _root_.aa.af.Cone Filter
open scoped Classical
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {C : ι → Type}
variable [∀ i, Finite (C i)]
variable [∀ i, Nonempty (C i)]
variable [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Y i)]
lemma diagonal (hu : ∃ n : ι → ℕ, Tendsto n u atTop)
    {D : Type} [Countable D] [Nonempty D] (p : D → ℕ → ι → Prop)
    (h : ∀ d, ∀ᶠ k in atTop, ∀ᶠ i in u, p d k i) :
    ∃ k : ι → ℕ, ∀ d, ∀ᶠ i in u, p d (k i) i := by
  obtain ⟨n,hn⟩ := hu
  obtain ⟨d,hd⟩ := exists_surjective_nat D
  have k2 (m : ℕ) : ∃ k, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i :=
    (show ∀ᶠ k in atTop, ∀ᶠ i in u, ∀ j : Fin m, p (d j) k i from
      by simp only [eventually_all]; exact fun _ => h _).exists
  choose k hk using k2
  let q i m := ∀ j : Fin m, p (d j) (k m) i
  let m i := Nat.findGreatest (q i) (n i)
  refine ⟨k ∘ m, fun d' => ?_⟩
  obtain ⟨j,rfl⟩ := hd d'
  filter_upwards [hk (j+1), hn.eventually (eventually_ge_atTop (j+1))] with i hi hni
  have hj : j+1 ≤ m i := Nat.le_findGreatest hni hi
  have hq : q i (m i) := Nat.findGreatest_spec hni hi
  exact hq ⟨j,hj⟩
end aa.af.aG.Internal
end
end
end
end
section
section
section
section
namespace aa.af.aG.Internal
open _root_.aa.af.Cone Filter
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {D : ι → Type}
variable [∀ i, Finite (D i)]
variable [∀ i, Nonempty (D i)]
variable {H : ι → Type}
variable [∀ i, Finite (H i)]
variable [∀ i, Nonempty (H i)]
section
variable {X Y : Type}
private lemma FE [Finite X] [Nonempty X] (c : ℝ) :
    (∑' _ : X, c) / Nat.card X = c := by
  let := Fintype.ofFinite X
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  field_simp
lemma __pp8 : type_of% @FE := @FE
end
end aa.af.aG.Internal
end
end
end
end
section
section
section
section
namespace aa.af.aG.Internal
open _root_.aa.af.Cone Filter
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {D : ι → Type}
variable [∀ i, Finite (D i)]
variable [∀ i, Nonempty (D i)]
variable {H : ι → Type}
variable [∀ i, Finite (H i)]
variable [∀ i, Nonempty (H i)]
section
variable {X Y : Type}
private lemma Gc [Finite X] [Finite Y] [Nonempty Y] (f : X → ℝ) :
    (∑' z : X × Y, f z.1) / Nat.card (X × Y) = (∑' x : X, f x) / Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ (Fintype.card Y : ℝ)]
  exact mul_div_mul_left _ _ (by positivity)
lemma __pp9 : type_of% @Gc := @Gc
end
end aa.af.aG.Internal
end
end
end
end
section
section
section
section
namespace aa.af.aG.Internal
open _root_.aa.af.Cone Filter
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable {D : ι → Type}
variable [∀ i, Finite (D i)]
variable [∀ i, Nonempty (D i)]
variable {H : ι → Type}
variable [∀ i, Finite (H i)]
variable [∀ i, Nonempty (H i)]
section
variable {X Y : Type}
private lemma E0 [Finite X] [Nonempty X] (f : X → Y) (s : Finset Y)
    (hs : (s : Set Y) ⊆ Set.range f) :
    ∑ _y ∈ s, Real.exp (-Real.log (Set.range f).ncard) ≤ 1 := by
  have hp : (0 : ℝ) < (Set.range f).ncard := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, Real.exp_log hp,
      ← div_eq_mul_inv, div_le_one hp]
  have h := Set.ncard_le_ncard hs (Set.finite_range f)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h
lemma __pp10 : type_of% @E0 := @E0
end
end aa.af.aG.Internal
end
end
end
end
section
section
section
section
namespace aa.af.aU.H
open _root_.aa.af.aU.G _root_.aa.af.Cone _root_.aa.af.Profile _root_.aa.af.aG MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
variable {a d : ℝ}
variable {f : ℝ → ℝ}
variable {m n : ℕ}
variable (hm : 0 < m)
variable (hn : 0 < n)
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]
lemma __pp11 : type_of% @rescale := @rescale
end aa.af.aU.H
end
end
end
end
section
section
section
section
namespace aa.af.aU.H
open _root_.aa.af.aU.G _root_.aa.af.Cone _root_.aa.af.Profile _root_.aa.af.aG MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
variable {a : ℝ}
variable {f : ℝ → ℝ}
variable {D : Type}
variable [Finite D]
private lemma common {α : Type*} (R : α → α → Prop) [IsTrans α R]
    (p : α → Prop) (hp : ∃ x, p x)
    (CL : ∀ x y, p x → p y → ∃ z, p z ∧ R x z ∧ R y z)
    (x : D → α) (hx : ∀ i, p (x i)) :
    ∃ z, p z ∧ ∀ i, R (x i) z := by
  have : Nonempty {x // p x} := ⟨hp.choose, hp.choose_spec⟩
  have hd : Directed R (fun x : {x // p x} => x.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := CL x y hx hy
    exact ⟨⟨z, hz⟩, h⟩
  obtain ⟨z, hz⟩ := hd.finite_le (fun i => ⟨x i, hx i⟩)
  exact ⟨_, z.property, hz⟩
lemma __pp12 : type_of% @common := @common
end aa.af.aU.H
end
end
end
end
section
section
section
section
namespace aa.c2.Witt.W
variable {p s : ℕ}
variable {R : Type*}
variable [CommRing R]
variable [Fact p.Prime]
section
open WittVector _root_.MvPolynomial
private lemma zd (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
lemma __pp13 : type_of% @zd := @zd
end
end aa.c2.Witt.W
end
end
end
end
section
section
section
section
namespace aa.c2.Witt.W
variable {p s : ℕ}
variable {R : Type*}
variable [CommRing R]
variable [Fact p.Prime]
section
open WittVector _root_.MvPolynomial
private lemma FB (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := zd 1)
  have := hi.ext (zd p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this
lemma __pp14 : type_of% @FB := @FB
end
end aa.c2.Witt.W
end
end
end
end
section
section
section
section
namespace aa.c2.Witt.W
variable {p s : ℕ}
variable {R : Type*}
variable [CommRing R]
variable [Fact p.Prime]
section
open WittVector _root_.MvPolynomial
private lemma Dk (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, FB, pow_succ, pow_mul]
lemma __pp15 : type_of% @Dk := @Dk
end
end aa.c2.Witt.W
end
end
end
end
section
section
section
namespace aa.af
open _root_.aa.bz _root_.aa.aK.Tensor
variable {K : Type}
variable [Field K]
section
variable (v : AbsoluteValue K ℝ)
variable (hv : IsNonarchimedean v)
variable {a : ℝ}
variable (ha : 0 < a)
include hv ha in
private lemma BL : IsNonarchimedean (fun x => v x ^ a) := by
  intro x y
  rw [← Real.rpow_max (v.nonneg _) (v.nonneg _) ha.le]
  exact Real.rpow_le_rpow (v.nonneg _) (hv x y) ha.le
lemma __pp16 : type_of% @BL := @BL
end
end aa.af
end
end
end
section
section
section
section
namespace aa.af.wR
open Real Filter Topology
variable {m n : ℕ}
private lemma Jd (a : ℝ) (h : ∀ n : ℕ, a^n ≤ n*m + (1 : ℝ)) : a ≤ 1 := by
  by_contra! ha
  have h0 : Tendsto (fun n : ℕ => (n*m+1) / a^n) atTop (𝓝 0) := by
    have c := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const (m : ℝ)
    simpa only [add_div, div_mul_eq_mul_div, pow_one, pow_zero, zero_mul, add_zero]
      using c.add (tendsto_pow_const_div_const_pow_of_one_lt 0 ha)
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' h0 fun n =>
    (one_le_div (pow_pos (zero_lt_one.trans ha) n)).mpr (h n))
lemma __pp17 : type_of% @Jd := @Jd
end aa.af.wR
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open _root_.aa.af.Cone _root_.aa.af.aG _root_.aa.af.Profile Filter
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
variable {s s' t : ℝ}
lemma Nt (hs : 0 ≤ s) (cD : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1-t)*s + t*s' :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs) (mul_nonneg ht.1 cD)
end aa.af.aU.fZ
end
end
end
end
section
section
section
namespace aa.af.aU
open Filter Polynomial
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
section
variable {m : ℕ}
private lemma Dm {α : Type*} {u : Filter α} {X : α → Type*}
    [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩
lemma __pp18 : type_of% @Dm := @Dm
end
end aa.af.aU
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open _root_.aa.af.Cone _root_.aa.af.aG _root_.aa.af.Profile Filter
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
open _root_.aa.af.Seed Real Topology
variable {A : Type}
variable [Field A]
variable [CharZero A]
variable [IsAlgClosed A]
variable (emb : A →+* B)
variable {h s b : ℝ}
omit [CharZero A] [IsAlgClosed A] in
lemma W7 {x : A} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, he, inv_one]⟩
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open _root_.aa.af.Cone _root_.aa.af.aG _root_.aa.af.Profile Filter
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
open _root_.aa.af.Seed Real Topology
variable {m : ℕ}
variable {h s : ℝ}
private lemma jE (a t : ℝ) (ha : 0 < a) (qH : a ≤ t) :
    let k := ⌊(t/a - 1) / p.val⌋₊
    let m := p.val*k + 1
    t - p.val*a ≤ m*a ∧ m*a ≤ t := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  let b := (t/a - 1) / p.val
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (a := b)
    (div_nonneg (sub_nonneg.mpr ((one_le_div ha).mpr qH)) hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one b)
  dsimp only
  push_cast
  rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ ha, ← le_div_iff₀ ha]
  unfold b at *
  constructor <;> linarith
lemma __pp19 : type_of% @jE := @jE
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
variable {F G : ℝ → ℝ}
variable {x : ℝ}
private lemma EU (hF : ConvexOn ℝ univ F) (hG : ConvexOn ℝ univ G)
    (h : Differentiable ℝ (F + G)) : Differentiable ℝ F := by
  intro x
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have dl := (uniqueDiffWithinAt_Iio x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (l.add (hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx))
  have dr := (uniqueDiffWithinAt_Ioi x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (r.add (hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx))
  have e : derivWithin F (Iio x) x = derivWithin F (Ioi x) x := by
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior hx,
      hG.leftDeriv_le_rightDeriv_of_mem_interior hx]
  refine HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp l, ?_⟩)
  rw [e]
  exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp r
lemma __pp20 : type_of% @EU := @EU
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
variable {F G : ℝ → ℝ}
variable {x : ℝ}
lemma deriv_limit {Z : Type*} {l : Filter Z} {f : Z → ℝ → ℝ} {d y : Z → ℝ} {a : ℝ}
    (hf : ∀ᶠ i in l, ConvexOn ℝ univ (f i) ∧ HasDerivAt (f i) (d i) (y i))
    (hF : HasDerivAt F a x)
    (h : ∀ᶠ t in 𝓝 x, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hy : Tendsto y l (𝓝 x))
    (hv : Tendsto (fun i => f i (y i)) l (𝓝 (F x))) :
    Tendsto d l (𝓝 a) := by
  obtain ⟨L,R⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have ahM : ∀ᶠ t in 𝓝 x, t ≠ x →
      Tendsto (fun i => slope (f i) (y i) t) l (𝓝 (slope F x t)) := by
    filter_upwards [h] with t ht ne
    simp_rw [slope_def_field]
    exact (ht.sub hv).div (tendsto_const_nhds.sub hy) (sub_ne_zero.mpr ne)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t,st,bt,tx⟩ := ((ahM.filter_mono nhdsWithin_le_nhds).and
      ((L.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (lt_mem_nhds tx), (st tx.ne).eventually (lt_mem_nhds bt)]
      with i hi yi si
    apply si.trans_le
    rw [slope_comm]
    exact hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  · intro b hb
    obtain ⟨t,st,tb,xt⟩ := ((ahM.filter_mono nhdsWithin_le_nhds).and
      ((R.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (gt_mem_nhds xt), (st xt.ne').eventually (gt_mem_nhds tb)]
      with i hi yi si
    exact (hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2).trans_lt si
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
open _root_.aa.af.oB _root_.aa.af.Profile MeasureTheory
open scoped ENNReal
variable {F : ℝ → ℝ}
variable {b s : ℝ}
namespace aA
private lemma Bw (a x : ℝ) (ht : 0 < s / b) :
    max (a - s / (b/x)) 0 = (s/b) * max (a / (s/b) - x) 0 := by
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_div_eq_mul_div, mul_div_right_comm]
lemma __pp21 : type_of% @Bw := @Bw
end aA
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
open _root_.aa.af.oB _root_.aa.af.Profile MeasureTheory
open scoped ENNReal
variable {F : ℝ → ℝ}
variable {b s : ℝ}
namespace aA
lemma Ge : MeasurableEmbedding (fun x => exp (-x)) :=
  (continuous_exp.comp continuous_neg).measurableEmbedding
    (exp_injective.comp neg_injective)
end aA
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
open MeasureTheory
open scoped ENNReal
variable {Z : Type*}
variable {l : Filter Z}
variable {ν : Z → Measure ℝ}
variable {ρ : Measure ℝ}
variable {f : ℝ → ℝ}
private lemma cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε) (hm : ∀ x ∈ Ioc a b, dist (f x) (f a) ≤ ε) :
    dist (∫ x in a..b, f x ∂ρ) (ρ.real (Ioc a b) * f a) ≤ ε * (b - a) := by
  have I5 : volume (Ioc a b) < ∞ := by simp
  have k2 := lt_of_le_of_lt (hρ _) I5
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hf.mono_measure hρ).integrableOn (integrableOn_const k2.ne)]
  simp only [dist_eq_norm] at hm
  refine (norm_setIntegral_le_of_norm_le_const k2 hm).trans
    (mul_le_mul_of_nonneg_left ?_ he)
  calc
    _ ≤ volume.real (Ioc a b) := ENNReal.toReal_mono I5.ne (hρ _)
    _ = b - a := volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hab))
lemma __pp22 : type_of% @cell := @cell
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
open MeasureTheory
open scoped ENNReal
variable {Z : Type*}
variable {l : Filter Z}
variable {ν : Z → Measure ℝ}
variable {ρ : Measure ℝ}
variable {f : ℝ → ℝ}
variable (hν : ∀ᶠ i in l, ν i ≤ volume)
variable (hρ : ρ ≤ volume)
variable (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))
include hν hρ h
private lemma interval (hf : Integrable f) (hc : UniformContinuous f)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x in a..b, f x ∂(ν i)) (∫ x in a..b, f x ∂ρ) < ε * (b-a) := by
  have vt : 0 < ε / 3 := by positivity
  obtain ⟨δ, di, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ vt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ di] at hn
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have hm (x : ℝ) (hx : x ∈ Ioc a b) : dist (f x) (f a) ≤ ε / 3 := by
      apply le_of_lt; apply hcont
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    filter_upwards [hν, (Metric.tendsto_nhds.mp ((h a b hab).mul_const (f a))) _
      (mul_pos vt (sub_pos.mpr hab))] with i hi hsmall
    apply (dist_triangle4 _ ((ν i).real (Ioc a b) * f a) (ρ.real (Ioc a b) * f a) _).trans_lt
    rw [dist_comm _ (∫ x in a..b, f x ∂ρ)]
    linarith [cell hf hi hab.le vt.le hm, cell hf hρ hab.le vt.le hm]
  | succ n ih =>
    let m := (a+b)/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m]; linarith) (by dsimp [m]; linarith),
      ih (show m < b by dsimp [m]; linarith) (by dsimp [m]; linarith)]
      with i hi hi₁ hi₂
    have add {μ : Measure ℝ} (kC : μ ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        (hf.mono_measure kC).intervalIntegrable (hf.mono_measure kC).intervalIntegrable
    rw [← add hi, ← add hρ]
    apply (dist_add_add_le ..).trans_lt
    calc
      _ < _ := add_lt_add hi₁ hi₂
      _ = _ := by ring
omit h hν hρ in
lemma __pp23 : type_of% @interval := @interval
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
open MeasureTheory
open scoped ENNReal
variable {Z : Type*}
variable {l : Filter Z}
variable {ν : Z → Measure ℝ}
variable {ρ : Measure ℝ}
variable {f : ℝ → ℝ}
variable (hν : ∀ᶠ i in l, ν i ≤ volume)
variable (hρ : ρ ≤ volume)
variable (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))
include hν hρ h
private lemma HM (hf : Integrable f) (hc : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x, f x ∂(ν i)) (∫ x, f x ∂ρ) < ε := by
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt : -r < r := by linarith
  have e (μ : Measure ℝ) : (∫ x in (-r)..r, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [intervalIntegral.integral_of_le lt.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hfx
    have := hs (subset_tsupport _ hfx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at this
    exact hx ⟨this.1, this.2.le⟩
  simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne'] using
    interval hν hρ h hf (hk.uniformContinuous_of_continuous hc) lt
      (div_pos he (sub_pos.mpr lt))
omit h hν hρ in
lemma __pp24 : type_of% @HM := @HM
end aa.af.aU.fZ
end
end
end
end
section
section
section
section
namespace aa.af.aU.fZ
open Set Filter Real
open scoped Topology
open MeasureTheory
open scoped ENNReal
variable {Z : Type*}
variable {l : Filter Z}
variable {ν : Z → Measure ℝ}
variable {ρ : Measure ℝ}
variable {f : ℝ → ℝ}
variable (hν : ∀ᶠ i in l, ν i ≤ volume)
variable (hρ : ρ ≤ volume)
variable (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))
include hν hρ h
lemma awF (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂(ν i)) l (𝓝 (∫ x, f x ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have vt : 0 < ε / 3 := by positivity
  obtain ⟨g,hk,k1,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le vt
  have err {μ : Measure ℝ} (kC : μ ≤ volume) :
      dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hf.mono_measure kC) (hg.mono_measure kC)]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure kC (.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm).trans k1)
  filter_upwards [hν, HM hν hρ h hg hc hk vt] with i hi hsmall
  apply (dist_triangle4 _ (∫ x, g x ∂(ν i)) (∫ x, g x ∂ρ) _).trans_lt
  rw [dist_comm _ (∫ x, f x ∂ρ)]
  linarith [err hi, err hρ]
end aa.af.aU.fZ
end
end
end
end
section
section
section
namespace aa.af.cE
open Filter Topology
variable {J P : Type}
variable {Y : P → J → Type}
lemma X7 (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne
end aa.af.cE
end
end
end
section
section
section
section
namespace aa.af.aU
open _root_.aa.af.Cone Filter Polynomial
open scoped Classical
namespace Construction
private lemma Gh {B : Type} [Field B] [CharZero B] {x : B}
    (hx : IsAlgebraic ℚ x) :
    ∃ f : ℤ[X], f.IsPrimitive ∧ aeval x f = 0 := by
  let := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨f, hn, he⟩ := hx.restrictScalars ℤ
  refine ⟨f.primPart, f.isPrimitive_primPart, ?_⟩
  rw [f.eq_C_content_mul_primPart, map_mul, aeval_C] at he
  exact (mul_eq_zero.mp he).resolve_left
    (Int.cast_ne_zero.mpr (mt content_eq_zero_iff.mp hn))
lemma __pp25 : type_of% @Gh := @Gh
end Construction
end aa.af.aU
end
end
end
end
section
section
section
section
namespace aa.af.aU
open _root_.aa.af.Cone Filter Polynomial
open scoped Classical
namespace Construction
private lemma De {R : Type} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hr : (p : R) = 0) {x : R} {f : ℤ[X]}
    (hf : f.IsPrimitive) (he : aeval x f = 0) :
    IsIntegral ℤ x := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have hx : IsAlgebraic (ZMod p) x := by
    refine ⟨f.map (algebraMap ℤ (ZMod p)), ?_, by rw [aeval_map_algebraMap, he]⟩
    intro h
    refine (Nat.prime_iff_prime_int.mp hp).not_isUnit (hf _ ((C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_))
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using congrArg (fun g : (ZMod p)[X] => g.coeff i) h
  exact isIntegral_trans x hx.isIntegral
lemma __pp26 : type_of% @De := @De
end Construction
end aa.af.aU
end
end
end
end
section
section
section
section
namespace aa.af.aU
open _root_.aa.af.Cone Filter Polynomial
open scoped Classical
namespace Construction
section
variable {B : Type}
variable [Field B]
variable (p : Nat.Primes)
variable {S : Subring B}
private lemma DD {R T : Type} [CommRing R] [CommRing T]
    [Algebra.FiniteType ℤ T] (f : T →+* R) (hf : Function.Surjective f)
    (hint : ∀ x, IsIntegral ℤ (f x))
    (n : ℕ) (hn : n ≠ 0) (hr : (n : R) = 0) : Finite R := by
  have hI : Algebra.IsIntegral ℤ R := by
    constructor
    intro x
    obtain ⟨y, rfl⟩ := hf x
    exact hint y
  have hF : Module.Finite ℤ R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hI, Algebra.FiniteType.of_surjective f.toIntAlgHom hf⟩
  let : NeZero n := ⟨hn⟩
  let : Algebra (ZMod n) R := (ZMod.castHom (ringChar.dvd hr) R).toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod n) R
  exact Module.finite_of_finite (ZMod n)
lemma __pp27 : type_of% @DD := @DD
end
end Construction
end aa.af.aU
end
end
end
end
section
section
section
section
namespace aa.af.aU
open _root_.aa.af.Cone Filter Polynomial
open scoped Classical
namespace Construction
section
variable {B : Type}
variable [Field B]
variable (p : Nat.Primes)
variable {S : Subring B}
private lemma Dj {s : Set B} (hs : s.Finite) :
    Algebra.FiniteType ℤ (Subring.closure s) :=
  (Subalgebra.fg_iff_finiteType _).mp
    (Subalgebra.fg_def.mpr ⟨s, hs, Algebra.adjoin_int s⟩)
lemma __pp28 : type_of% @Dj := @Dj
end
end Construction
end aa.af.aU
end
end
end
end
section
section
section
section
namespace aa.af
open _root_.aa.aK.Arith Filter Topology
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace Gauss
variable {A : Type}
variable [Field A]
variable {i : K →+* A}
private lemma Ds (k : Type) [Field k] [Algebra k A] [IsAlgClosed A] :
    Nonempty (AlgebraicClosure k →+* A) :=
  ⟨(IsAlgClosed.lift (R := k)).toRingHom⟩
lemma __pp29 : type_of% @Ds := @Ds
end Gauss
end aa.af
end
end
end
end
section
section
section
section
open Finset Real
open scoped BigOperators
namespace OAI.Combinatorics
namespace dJ
variable {n d : ℕ}
private lemma sum_single (j : Fin n) (v : ℕ) :
    ∑ i, (Pi.single j v : Fin n → ℕ) i = v := by
  simp [Pi.single_apply]
lemma __pp30 : type_of% @sum_single := @sum_single
end dJ
end OAI.Combinatorics
end
end
end
end
section
section
section
section
namespace aa.af.Degree
open Real _root_.Matrix
variable {K n : Type}
variable [Field K]
lemma aAJ {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {s : Finset n} {f : n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
end aa.af.Degree
end
end
end
end
section
section
section
namespace MvPolynomial
variable {σ τ R S : Type*}
variable [CommSemiring R]
variable [CommSemiring S]
lemma Sj {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
end MvPolynomial
end
end
end
section
section
section
namespace MvPolynomial
variable {σ τ R S : Type*}
variable [CommSemiring R]
variable [CommSemiring S]
lemma ajy {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  Sj h
end MvPolynomial
end
end
end
section
section
section
namespace MvPolynomial
variable {σ τ R S : Type*}
variable [CommSemiring R]
variable [CommSemiring S]
lemma anr {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
end MvPolynomial
end
end
end
section
section
section
namespace MvPolynomial
variable {σ τ R S : Type*}
variable [CommSemiring R]
variable [CommSemiring S]
lemma anq {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
end MvPolynomial
end
end
end
section
section
section
namespace MvPolynomial
variable {σ τ R S : Type*}
variable [CommSemiring R]
variable [CommSemiring S]
lemma ajU {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
end MvPolynomial
end
end
end
section
section
section
section
namespace aa.aK.tq
variable {σ τ υ : Type*}
variable {R S : Type*}
variable {I J K : Type*}
variable {d : ℕ}
open _root_.MvPolynomial
open scoped _root_.Matrix
variable [CommSemiring R]
variable [CommSemiring S]
lemma ajY [Fintype I] (idx : I → σ →₀ ℕ)
    (hi : Function.Injective idx) (p : MvPolynomial σ R)
    (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ∑ i, monomial (idx i) (coeff (idx i) p) = p := by
  classical
  ext m
  by_cases hm : m ∈ Set.range idx
  · obtain ⟨i, rfl⟩ := hm
    simp [coeff_sum, coeff_monomial, hi.eq_iff]
  · have hne (i : I) : idx i ≠ m := fun h => hm ⟨i, h⟩
    have hz : coeff m p = 0 := notMem_support_iff.mp fun h => hm (hp _ h)
    simp [coeff_sum, coeff_monomial, hne, hz]
end aa.aK.tq
end
end
end
end
section
section
section
section
namespace aa.af.Degree
open _root_.aa.af.Cone _root_.aa.af.Cone.Body Real
variable {X I J : Type}
variable {n : ℕ}
namespace c1
variable [Finite X]
variable [Fintype I]
variable {s : I → J → ℝ}
variable [Fintype J]
variable [Nonempty X]
open Filter _root_.aa.aK.Tensor _root_.aa.bz
private lemma GQ (w : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ w * log (Nat.card (J → I → Fin (n*m+1))) ≤ n * ε := by
  classical
  have h := (Gauss.JX m (by positivity)).const_mul
    (w * Fintype.card J * Fintype.card I)
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds hε))).exists
  refine ⟨n, hn, ?_⟩
  rw [← div_le_iff₀' (by positivity)]
  simp [Nat.card_eq_fintype_card, log_pow, ← mul_assoc]
  simpa only [← mul_div_assoc] using h
lemma __pp31 : type_of% @GQ := @GQ
end c1
end aa.af.Degree
end
end
end
end
section
section
section
section
namespace aa.af.Degree
open Filter Topology _root_.aa.af.Cone Real
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
variable {Ω I J : Type}
variable [Fintype I]
variable [Fintype J]
private lemma Iq {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : 0 < t), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : t < 0), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))
lemma __pp32 : type_of% @Iq := @Iq
end aa.af.Degree
end
end
end
end
section
section
section
namespace aa.af.a1.bB
open _root_.aa.af.Cone _root_.aa.af.ef _root_.aa.aK.Arith MeasureTheory _root_.aa.af.Profile _root_.aa.af.Asymptotic Filter Topology
open scoped Classical
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {X : Type}
variable {J D : Type}
variable {N : ℕ}
namespace e4
variable {κ : ℝ}
private lemma vT {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
    (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)
lemma __pp33 : type_of% @vT := @vT
end e4
end aa.af.a1.bB
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open Real _root_.NumberField
variable {K J S : Type}
variable [Field K]
variable [Finite S]
variable {r : J → ℝ}
private lemma card_Icc {a b : ℤ} (h : a ≤ b) :
    (Nat.card (Set.Icc a b) : ℝ) = b - (a : ℝ) + 1 := by
  rw [← Finset.coe_Icc, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    show (b : ℝ) - a + 1 = b + 1 - (a : ℝ) by ring]
  exact_mod_cast Int.card_Icc_of_le a b (by omega)
lemma __pp34 : type_of% @card_Icc := @card_Icc
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open Real _root_.NumberField
variable {K J S : Type}
variable [Field K]
variable [Finite S]
variable {r : J → ℝ}
variable {X : Type}
variable [Finite X]
variable [Nonempty X]
lemma Xf {Y : Type} [Fintype J] (f : X → Y)
    (c : Y → J → ℤ) (hc : Function.Injective c)
    (lo hi : J → ℝ) (h : ∀ x j, (c (f x) j : ℝ) ∈ Set.Icc (lo j) (hi j)) :
    log (Set.range f).ncard ≤ ∑ j, log (hi j - lo j + 1) := by
  let s (j : J) := Set.Icc ⌈lo j⌉ ⌊hi j⌋
  have hm (x : X) (j) : c (f x) j ∈ s j :=
    ⟨Int.ceil_le.mpr (h x j).1, Int.le_floor.mpr (h x j).2⟩
  let g (y : Set.range f) (j) : s j := ⟨c y j, by obtain ⟨_, x, rfl⟩ := y; exact hm x j⟩
  have hg : Function.Injective g := fun _ _ he =>
    Subtype.ext (hc (funext fun j => congrArg Subtype.val (congrFun he j)))
  rw [← Nat.card_coe_set_eq]
  refine (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective g hg))).trans ?_
  have hn (j) : (s j).Nonempty := ⟨_, hm (Classical.arbitrary X) j⟩
  have hp (j) : 0 < (Nat.card (s j) : ℝ) := by
    have : Nonempty (s j) := (hn j).to_subtype
    exact_mod_cast Nat.card_pos
  rw [Nat.card_pi, Nat.cast_prod, Real.log_prod (fun j _ => (hp j).ne')]
  refine Finset.sum_le_sum fun j _ => Real.log_le_log (hp j) ?_
  rw [card_Icc (Set.nonempty_Icc.mp (hn j))]
  linarith [Int.le_ceil (lo j), Int.floor_le (hi j)]
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open Real _root_.NumberField
variable {K J S : Type}
variable [Field K]
variable [Finite S]
variable {r : J → ℝ}
variable {X : Type}
variable [Finite X]
variable [Nonempty X]
lemma UT {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + y * δ) :
    log x ≤ log y + δ := by
  rw [← sub_le_iff_le_add', ← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open Real _root_.NumberField
variable {K J S : Type}
variable [Field K]
variable [Finite S]
variable {r : J → ℝ}
variable {X : Type}
variable [Finite X]
variable [Nonempty X]
private lemma Gb {r ℓ : ℝ} (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    log (2 * (exp r + exp (r+ℓ)) + 1) ≤
      log (2 * ⌊exp (r+ℓ)⌋ + 1 : ℝ) + 4 * exp (-ℓ) := by
  have h₁ := one_le_exp_iff.mpr hr
  have h₂ := one_le_exp_iff.mpr (add_nonneg hr hℓ)
  have hf := Int.lt_floor_add_one (exp (r+ℓ))
  have hy : exp (r+ℓ) ≤ 2 * ⌊exp (r+ℓ)⌋ + 1 := by linarith
  refine UT (by positivity) (lt_of_lt_of_le (exp_pos _) hy) ?_
  have h₃ := mul_le_mul_of_nonneg_right hy (exp_pos (-ℓ)).le
  rw [← exp_add, add_neg_cancel_right] at h₃
  linarith
lemma __pp35 : type_of% @Gb := @Gb
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open Real _root_.NumberField
variable {K J S : Type}
variable [Field K]
variable [Finite S]
variable {r : J → ℝ}
variable {X : Type}
variable [Finite X]
variable [Nonempty X]
open Filter
omit [Nonempty X] in
lemma exists_bound (b : Module.Basis S ℤ (𝓞 K)) (f : X → 𝓞 K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R := by
  obtain ⟨R, hR⟩ := Finite.exists_le
    (fun p : X × S => |(b.equivFun (f p.1) p.2 : ℝ)|)
  refine ⟨max R 0, le_max_right _ _, fun x i => (hR (x,i)).trans ?_⟩
  linarith [le_max_left R 0, Real.add_one_le_exp (max R 0)]
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open _root_.aa.af.Cone Filter _root_.NumberField Real
private lemma lL {D R ℓ : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) :
    (4 * (1+D) + (R+2*ℓ+2)) * (exp (ℓ/2))⁻¹ ≤
      (R + 14 + 4*D) * exp (-ℓ/4) := by
  rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc, ← exp_add,
    show -ℓ/4 + ℓ/2 = ℓ/4 by ring]
  have hv := Real.add_one_le_exp (ℓ/4)
  have hw : 1 ≤ exp (ℓ/4) := one_le_exp_iff.mpr (by positivity)
  nlinarith
lemma __pp36 : type_of% @lL := @lL
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.a1.bB.e4.bV
open _root_.aa.af.Cone _root_.aa.af.ef _root_.aa.af.aG _root_.aa.af.Profile _root_.aa.aK.Arith _root_.aa.af.Asymptotic Filter
open scoped Classical
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {X : Type}
variable {J D : Type}
variable {N : ℕ}
variable {κ : ℝ}
variable {T : ℝ}
variable [Fintype J]
variable [Fintype D]
variable [Finite X]
variable [Nonempty X]
private lemma AX {G : Type} [AddCommGroup G] (p b e a z : G) :
    p + b + e - (a + b + e) - z = p - a - z := by abel
lemma __pp37 : type_of% @AX := @AX
end aa.af.a1.bB.e4.bV
end
end
end
end
section
section
section
section
open Real Finset
open scoped BigOperators
namespace aa.af.db
open _root_.OAI.Combinatorics
private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (log y - log x + 1) ≤ y := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact hy.le
  rw [← log_div hy.ne' h.ne', mul_comm, ← le_div_iff₀ h, ← le_sub_iff_add_le]
  exact log_le_sub_one_of_pos (by positivity)
lemma __pp38 : type_of% @tangent := @tangent
end aa.af.db
end
end
end
end
section
section
section
namespace aa.af.db
open Real Finset
open scoped BigOperators RealInnerProductSpace
private lemma Ff {ν ι : Type} [Fintype ι] [Fintype (ν → Bool)]
    (v : ι → ν) (hv : Function.Injective v) (z : ι → ℂ) :
    (𝔼 d : ν → Bool, ‖∑ i, if d (v i) then -z i else z i‖ ^ 2) = ∑ i, ‖z i‖ ^ 2 := by
  classical
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [← Fintype.expect_const (ι := ν → Bool) ⟪z i, z i⟫]
    refine expect_congr rfl fun d _ => ?_
    split
    · rw [inner_neg_left, inner_neg_right, neg_neg]
    · rfl
  · intro j _ h
    rw [← neg_eq_self, ← expect_neg_distrib]
    let e : (ν → Bool) ≃ (ν → Bool) := Equiv.piCongrRight fun a =>
      if v i = a then ⟨not, not, Bool.not_not, Bool.not_not⟩ else Equiv.refl _
    apply Fintype.expect_equiv e
    intro d
    rw [← inner_neg_left]
    congr 1
    · cases hd : d (v i) <;> simp [e, hd]
    · simp [e, hv.ne h.symm]
  · simp
lemma __pp39 : type_of% @Ff := @Ff
end aa.af.db
end
end
end
section
section
section
section
namespace aa.af.db
open _root_.aa.af.Gauss _root_.aa.af.Cone _root_.aa.aK.Arith Finset
open scoped BigOperators
variable {K A X S B : Type}
variable {ι : S → Type}
variable [Field A]
variable [Field B]
namespace bS
variable [Fintype S]
variable [∀ s, Fintype (ι s)]
variable [Field K]
variable [NumberField K]
variable {e : K →+* A}
private lemma GR {ι' : Type} [Fintype ι'] [Nonempty ι']
    {b κ q d c p a z z' W : ℝ} {M c' : ι' → ℝ}
    (hb : 0 < b) (hk : 0 < κ) (hM : 𝔼 i, M i ≤ b * a)
    (ht : z ≤ z' + W * (c-p))
    (hpf : z' ≤ 𝔼 i, (κ/b * (M i + d) + (c' i - p) + q * (c-p))) :
    z ≤ (𝔼 i, (c' i - c)) + κ/b * d + κ*a + (1+q+W) * (c-p) := by
  rw [expect_add_distrib, Fintype.expect_const, expect_add_distrib, ← mul_expect,
    expect_add_distrib, Fintype.expect_const, expect_sub_distrib, Fintype.expect_const] at hpf
  rw [expect_sub_distrib, Fintype.expect_const]
  have ub : κ/b * (𝔼 i, M i) ≤ κ*a :=
    (mul_le_mul_of_nonneg_left hM (div_nonneg hk.le hb.le)).trans_eq (by field_simp)
  linear_combination ht + hpf + ub
lemma __pp40 : type_of% @GR := @GR
end bS
end aa.af.db
end
end
end
end
section
section
section
section
namespace aa.af.db
open _root_.aa.af.Gauss _root_.aa.af.Cone _root_.aa.aK.Arith Finset _root_.aa.af.Asymptotic Filter Topology
open scoped BigOperators
variable {K A S : Type}
variable [Field K]
variable [NumberField K]
variable [Field A]
variable {e : K →+* A}
variable {ι : S → Type}
variable [Fintype S]
variable [∀ s, Fintype (ι s)]
variable {X : ℕ → Type}
variable [∀ n, Nonempty (X n)]
variable (Q : ∀ s, ι s → ℝ)
private lemma close {a c κ W x y : ℝ}
    (h : ∀ q : ℝ, 0 ≤ q → a ≤ c + κ*x + (1+q+W) * (κ/(1+q) * y)) :
    a ≤ c + κ*(x+y) := by
  have ht : Tendsto (fun q : ℝ => κ/(1+q)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ tendsto_id)
  have cF : Tendsto (fun q => c + κ*(x+y) + W * (κ/(1+q) * y)) atTop
      (𝓝 (c + κ*(x+y))) := by
    simpa using ((ht.mul_const y).const_mul W).const_add (c + κ*(x+y))
  refine ge_of_tendsto cF ?_
  filter_upwards [eventually_ge_atTop 0] with q hq
  exact (h q hq).trans_eq (by field_simp; ring)
lemma __pp41 : type_of% @close := @close
end aa.af.db
end
end
end
end
section
section
section
section
open _root_.NumberField
open scoped Classical BigOperators
namespace aa.aK.Arith
variable {K L : Type*}
variable [Field K]
variable [NumberField K]
variable [Field L]
variable [NumberField L]
open Function
section
variable {α β M : Type*}
variable [DecidableEq β]
variable [AddCommMonoid M]
variable (p : α → β)
variable {f : α → M}
lemma arW (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
end
end aa.aK.Arith
end
end
end
end
section
section
section
section
open _root_.NumberField
open scoped Classical BigOperators
namespace aa.aK.Arith
variable {K L : Type*}
variable [Field K]
variable [NumberField K]
variable [Field L]
variable [NumberField L]
open Function
section
variable {α β M : Type*}
variable [DecidableEq β]
variable [AddCommMonoid M]
variable (p : α → β)
variable {f : α → M}
lemma aqg [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
end
end aa.aK.Arith
end
end
end
end
section
section
section
section
namespace aa.af.aG
open _root_.aa.af.Cone Filter
namespace aO
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)]
variable [∀ i, AddCommGroup (Z i)]
variable {κ : Type*}
variable {s : Finset κ}
lemma M1 {α β : Type*} [SemilatticeSup α] [OrderBot α]
    [SemilatticeSup β] [OrderBot β]
    (f : α → β) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥)
    (s : Finset κ) (p : κ → α) :
    f (s.sup p) = s.sup (fun i => f (p i)) :=
  map_finset_sup (⟨⟨f, h⟩, hb⟩ : SupBotHom α β) s p
end aO
end aa.af.aG
end
end
end
end
section
section
section
section
namespace aa.af.cI
open _root_.aa.af.Profile MeasureTheory Filter
variable {p : Nat.Primes}
variable {t r : ℝ}
lemma fB (p : Nat.Primes) : (1 : ℝ) < p.val := by
  exact_mod_cast p.prop.one_lt
end aa.af.cI
end
end
end
end
section
section
section
section
namespace aa.af.cI
open _root_.aa.af.Profile MeasureTheory Filter
variable {p : Nat.Primes}
variable {t r : ℝ}
lemma pF (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (fB _)
end aa.af.cI
end
end
end
end
section
section
section
open _root_.NumberField _root_.aa.aK.Arith Filter
namespace aa.af.aR
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace oT
variable {p : ℕ}
variable [Fact p.Prime]
variable {F : Type}
section
variable {A B : Type}
variable [Field A]
variable [CharZero A]
variable [Field B]
variable [CharZero B]
lemma mem_range [IsAlgClosed A] (g : A →+* B) {x} (hx : IsAlgebraic ℚ x) :
    x ∈ g.range := by
  let := g.toAlgebra
  have h : x ∈ algebraicClosure A B := mem_algebraicClosure_iff.mpr (hx.tower_top A)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A B),
    IntermediateField.mem_bot] at h
  exact h
end
end oT
end aa.af.aR
end
end
end
section
section
section
open _root_.NumberField _root_.aa.aK.Arith Filter
namespace aa.af.aR
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace oT
variable {p : ℕ}
variable [Fact p.Prime]
variable {F : Type}
section
variable {A B : Type}
variable [Field A]
variable [CharZero A]
variable [Field B]
variable [CharZero B]
lemma ago (g : A →+* B) [Algebra.IsAlgebraic ℚ A] (x : A) :
    IsAlgebraic ℚ (g x) :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom g.toRatAlgHom
end
end oT
end aa.af.aR
end
end
end
section
section
section
open _root_.NumberField _root_.aa.aK.Arith Filter
namespace aa.af.aR
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace oT
variable {p : ℕ}
variable [Fact p.Prime]
variable {F : Type}
section
variable {A B : Type}
variable [Field A]
variable [CharZero A]
variable [Field B]
variable [CharZero B]
lemma factor [IsAlgClosed A] (g : A →+* B) (f : K →+* B) :
    ∃ e : K →+* A, ∀ x, g (e x) = f x := by
  let f₁ := f.codRestrict g.range fun x => mem_range _ (ago f x)
  let h := RingEquiv.ofLeftInverse (Function.leftInverse_invFun g.injective)
  exact ⟨h.symm.toRingHom.comp f₁, fun x => congrArg Subtype.val
    (h.apply_symm_apply (f₁ x))⟩
end
end oT
end aa.af.aR
end
end
end
section
section
section
open _root_.NumberField _root_.aa.aK.Arith Filter
namespace aa.af.aR
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace oT
variable {p : ℕ}
variable [Fact p.Prime]
variable {F : Type}
section
open IsUltrametricDist
variable [NormedField F]
variable [IsUltrametricDist F]
lemma aAD {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x + y - z‖ ≤ r) :
    ‖z - (x' + y')‖ ≤ r := by
  rw [show z - (x' + y') = -(x + y - z) + ((x - x') + (y - y')) by abel]
  exact (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans (max_le hx hy)))
end
end oT
end aa.af.aR
end
end
end
section
section
section
open _root_.NumberField _root_.aa.aK.Arith Filter
namespace aa.af.aR
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace oT
variable {p : ℕ}
variable [Fact p.Prime]
variable {F : Type}
section
open IsUltrametricDist
variable [NormedField F]
variable [IsUltrametricDist F]
lemma aCn {r : ℝ} {x y x' y' z : F}
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hz : ‖x * y - z‖ ≤ r) (bO : ‖x'‖ ≤ 1) (c6 : ‖y‖ ≤ 1) :
    ‖z - x' * y'‖ ≤ r := by
  rw [show z - x' * y' = -(x * y - z) + ((x - x') * y + x' * (y - y')) by ring]
  refine (norm_add_le_max ..).trans (max_le ((norm_neg _).le.trans hz) ((norm_add_le_max ..).trans
    (max_le ?_ ?_)))
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) c6).trans hx
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) bO).trans hy
end
end oT
end aa.af.aR
end
end
end
section
section
section
open _root_.NumberField _root_.aa.aK.Arith Filter
namespace aa.af.aR
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace oT
variable {p : ℕ}
variable [Fact p.Prime]
variable {F : Type}
section
open IsUltrametricDist
variable [NormedField F]
variable [IsUltrametricDist F]
lemma approx {A : Type} [Field A] (g : A →+* F)
    (hg : DenseRange g) {ε : ℝ} (he : 0 < ε) (x : F) :
    ∃ y, ‖x - g y‖ ≤ ε ∧ ‖g y‖ = ‖x‖ ∧ (∀ z, x = g z → y = z) := by
  by_cases hx : x ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by simpa using he.le, rfl, fun _ h => g.injective h⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; exact hx ⟨0, map_zero _⟩)
  obtain ⟨y, hy⟩ := hg.exists_dist_lt x (lt_min he hn)
  rw [dist_eq_norm, lt_min_iff] at hy
  refine ⟨y, hy.1.le, ?_, fun z e => (hx ⟨z,e.symm⟩).elim⟩
  have : ‖x‖ = ‖-g y‖ :=
    norm_eq_of_add_norm_lt_max (by rw [← sub_eq_add_neg]; exact hy.2.trans_le (le_max_left ..))
  simpa using this.symm
end
end oT
end aa.af.aR
end
end
end
section
section
section
section
namespace aa.af.cI.lO
open _root_.aa.aK.Arith _root_.aa.af.Cone _root_.aa.af.aG _root_.aa.af.Profile Filter _root_.aa.c2.Witt
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {κ : ℝ}
variable (hκ : 0 < κ)
variable {k s : ℕ}
variable {t : ℝ}
private lemma GO {R : Type} [CommRing R] {n : ℕ} (h : (n:R) = 0) (x : ℕ) :
    ((x % n : ℕ) : R) = x := by
  simpa [h] using congrArg (Nat.cast (R := R)) (Nat.mod_add_div x n)
lemma __pp42 : type_of% @GO := @GO
end aa.af.cI.lO
end
end
end
end
section
section
section
section
namespace aa.af.cI
open _root_.aa.af.aG _root_.aa.af.Cone Filter _root_.NumberField
open _root_.aa.af.aG.aO
variable {ι : Type}
variable {u : Ultrafilter ι}
variable {p : Nat.Primes}
variable {K : Type}
variable [Field K]
variable [NumberField K]
namespace Frame
variable {m : ℕ}
private lemma dvd_choose {q d n i : ℕ} (hi : i ≤ d) (hd : d ≤ n)
    (h : q^d * d.factorial ∣ n) :
    q^i ∣ n.choose i := by
  cases i with
  | zero => simp
  | succ i =>
    rcases n with _|n
    · omega
    rw [← mul_dvd_mul_iff_right (Nat.succ_ne_zero i), ← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_factorial (by omega) hi)).trans h) _
lemma __pp43 : type_of% @dvd_choose := @dvd_choose
end Frame
end aa.af.cI
end
end
end
end
section
section
section
section
namespace aa.af.cI
open Filter MeasureTheory _root_.aa.af.Spectral _root_.aa.af.Profile
variable {p : Nat.Primes}
namespace uL
private lemma HY {a w c d z : ℝ} (hw : 0 ≤ w) (ha : w/2 ≤ a)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hd : 0 ≤ z+d) :
    let l := a - w/2
    let h := a + w/2
    let u := max l (h-c)
    let v := u + z + min w (min (2*c-w) d)
    0 ≤ v ∧ v ≤ h + z ∧ v ≤ l + (z+c) ∧ v ≤ u + (z+d) := by
  intro l h u v
  have : l = a-w/2 := rfl
  have : h = a+w/2 := rfl
  have hw' := min_le_left w (min (2*c-w) d)
  have f3 := (min_le_right w _).trans (min_le_right (2*c-w) d)
  have hc' := (min_le_right w _).trans (min_le_left (2*c-w) d)
  refine ⟨?_, ?_, ?_, by unfold v; linarith only [f3]⟩
  · have hl : l ≤ u := le_max_left ..
    have hh : h-c ≤ u := le_max_right ..
    unfold v
    rw [← sub_le_iff_le_add', le_min_iff, le_min_iff]
    constructor
    · linarith
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
lemma __pp44 : type_of% @HY := @HY
end uL
end aa.af.cI
end
end
end
end
section
section
section
section
open _root_.NumberField
open scoped BigOperators
namespace aa.af
open _root_.aa.af.Cone _root_.aa.af.a1
lemma UG {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Fintype (∀ i, X i)]
    (i : ι) (f : X i → ℝ) :
    𝔼 x : (∀ i, X i), f (x i) = 𝔼 y, f y := by
  classical
  calc
    _ = 𝔼 p : X i × ((j : {j // j ≠ i}) → X j), f p.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i X) _ _ (fun _ => rfl)
    _ = _ := by rw [← Finset.univ_product_univ, Finset.expect_product]; simp
end aa.af
end
end
end
end
section
section
section
section
open _root_.NumberField
open scoped BigOperators
namespace aa.af
open _root_.aa.af.Cone _root_.aa.af.a1
lemma apW {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) :
    (𝔼 i, Real.log (f i)) ≤ Real.log (𝔼 i, f i) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (p := f) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (by intros; positivity) (by simp) (fun i _ => hf i)
  simpa only [Finset.expect_eq_sum_div_card, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
    div_eq_inv_mul] using h
end aa.af
end
end
end
end
section
section
section
section
namespace aa.af.bP.Tree
open Real _root_.NumberField Module _root_.aa.af.Spectral _root_.aa.af.a1
open scoped BigOperators Classical
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {D : ℕ}
variable {ε : ℝ}
variable {A J : Type}
variable {l : ℕ}
namespace bV
variable [Fintype A]
variable [DecidableEq A]
variable [Fintype J]
section Widen
private lemma En {a b c d : ℝ} (hd : 0 < d) (h : a + d * c ≤ b) :
    a / d + c ≤ b / d := by
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)
lemma __pp45 : type_of% @En := @En
end Widen
end bV
end aa.af.bP.Tree
end
end
end
end
section
section
section
section
namespace aa.af.bP.Tree
open Real _root_.NumberField Module _root_.aa.af.Spectral _root_.aa.af.a1
open scoped BigOperators Classical
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {D : ℕ}
variable {ε : ℝ}
variable {A J : Type}
variable {l : ℕ}
namespace bV
variable [Fintype A]
variable [DecidableEq A]
variable [Fintype J]
section Widen
variable [Nonempty A]
private lemma D6 {a b c d : ℝ} (hd : 0 < d) (h : a ≤ b + d * c) :
    a / d - c ≤ b / d := by
  rw [sub_le_iff_le_add]
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)
lemma __pp46 : type_of% @D6 := @D6
end Widen
end bV
end aa.af.bP.Tree
end
end
end
end
section
section
section
section
namespace aa.af.bP.Tree
open Real _root_.NumberField Module _root_.aa.af.Spectral _root_.aa.af.a1
open scoped BigOperators Classical
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {D : ℕ}
variable {ε : ℝ}
variable {A : Type}
open Filter _root_.aa.aK.Arith
variable {U t : ℝ}
private lemma Hb {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hl.eventually (eventually_ge_atTop 1)).and h))
  exact ⟨m*d, dvd_mul_right .., hd (m*d) (Nat.le_mul_of_pos_left _ hm)⟩
lemma __pp47 : type_of% @Hb := @Hb
end aa.af.bP.Tree
end
end
end
end
section
section
section
namespace aa.af.bP
open _root_.aa.af.aG _root_.aa.af.Cone _root_.aa.af.a1 _root_.aa.af.Spectral _root_.aa.af.bP.Bm
open Real Module _root_.aa.aK.Arith
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {κ : ℝ}
lemma normalize {x y z p q d b : ℝ} (hd : 0 < d)
    (h : x ≤ (1 / 2) * y + (1 / 2) * z + (d * p - (d * q + d * b) / 2)) :
    2 * (x / d - p) + b ≤ (y / d - q) + z / d := by
  field_simp
  linarith
end aa.af.bP
end
end
end
section
section
section
section
namespace aa.af.aG.eE.Residual
open _root_.aa.af.Cone _root_.NumberField
open scoped _root_.Matrix
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {A : Type}
variable [Fintype A]
variable {B : Matrix A A (𝓞 K)}
variable {h w : A → ℝ}
variable {len : (K →+* ℂ) → A → ℝ}
private lemma lattice {x : 𝓞 K} (hx : ∀ σ : K →+* ℂ, |(σ x).re + (σ x).im| < 1) :
    x = 0 := by
  by_contra hn
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hn
  have hp := abs_lt.mp (hx σ)
  have hn := abs_lt.mp (hx ((starRingEnd ℂ).comp σ))
  simp only [RingHom.comp_apply, Complex.conj_re, Complex.conj_im] at hn
  refine (hσ.trans (Complex.norm_le_abs_re_add_abs_im _)).not_gt ?_
  rw [abs_eq_max_neg, abs_eq_max_neg, max_add, add_max, add_max, max_lt_iff, max_lt_iff,
    max_lt_iff]
  exact ⟨⟨hp.2,hn.2⟩,⟨by linarith, by linarith⟩⟩
lemma __pp48 : type_of% @lattice := @lattice
end aa.af.aG.eE.Residual
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open _root_.aa.af.Cone Real
open scoped BigOperators
open Equiv
private lemma GA (n : ℤ) : (intEquivNat n : ℝ) ≤ 2 * |(n : ℝ)| := by
  have h : (intEquivNat n : ℤ) ≤ 2 * |n| := by
    cases n with
    | ofNat k =>
      change ((2 * k : ℕ) : ℤ) ≤ _
      simp
    | negSucc k =>
      change ((2 * k + 1 : ℕ) : ℤ) ≤ _
      rw [abs_of_neg (Int.negSucc_lt_zero k)]
      omega
  exact_mod_cast h
lemma __pp49 : type_of% @GA := @GA
end aa.af.aG.eE
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE.Residual
open _root_.aa.af.Cone Real _root_.NumberField
open scoped BigOperators _root_.Matrix
variable {X A : Type}
section Moment
variable [Fintype X]
private lemma F4 (f g : X → ℂ) (e : X ≃ X)
    (hf : ∀ x, f (e x) = f x) (hg : ∀ x, g (e x) = -g x) :
    (𝔼 x, ‖g x + f x‖^2) = (𝔼 x, ‖g x‖^2) + 𝔼 x, ‖f x‖^2 := by
  simp_rw [add_comm (g _) (f _)]
  rw [add_comm]
  have h : (𝔼 x, ‖f x - g x‖^2) = (𝔼 x, ‖f x + g x‖^2) :=
    Fintype.expect_equiv e _ _ fun x => by rw [hf, hg, sub_eq_add_neg]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  nth_rw 2 [← h]
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib, Finset.mul_expect]
  exact Finset.expect_congr rfl fun x _ => parallelogram_law_with_norm ℝ (f x) (g x)
lemma __pp50 : type_of% @F4 := @F4
end Moment
end aa.af.aG.eE.Residual
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE.Residual
open _root_.aa.af.Cone Real _root_.NumberField
open scoped BigOperators _root_.Matrix
variable {X A : Type}
section Moment
variable [Fintype X]
private lemma GU (f : X → A → ℂ)
    (hf : ∀ a, ∃ e : X ≃ X, (∀ x, f (e x) a = -f x a) ∧
      (∀ x b, b ≠ a → f (e x) b = f x b)) (s : Finset A) :
    (𝔼 x, ‖∑ a ∈ s, f x a‖^2) = ∑ a ∈ s, 𝔼 x, ‖f x a‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨e,he,h⟩ := hf a
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact F4 _ _ e (fun x => Finset.sum_congr rfl fun b hb =>
      h x b (ne_of_mem_of_not_mem hb ha)) he
lemma __pp51 : type_of% @GU := @GU
end Moment
end aa.af.aG.eE.Residual
end
end
end
end
section
section
section
section
namespace aa.af.aG.eE
open _root_.aa.af.Cone Filter _root_.NumberField Real
open scoped _root_.Matrix
private lemma Hf {d m : ℝ} (hd : 50 ≤ d) (hm : 8 * m ≤ d) (C4 : 0 ≤ m) :
    m * (5 * d + 7) ≤ d ^ 2 := by
  have CZ : 0 ≤ d := by linarith
  calc
    _ ≤ m * (8 * d) := by gcongr; linarith
    _ = (8*m) * d := by ring
    _ ≤ d * d := by gcongr
    _ = _ := by ring
lemma __pp52 : type_of% @Hf := @Hf
end aa.af.aG.eE
end
end
end
end
section
section
section
namespace aa.af.al.aB
open Real
namespace eK
lemma ve (x y : ℕ) (h : x ≤ y) : (x:ℝ) ≤ y := Nat.cast_le.mpr h
end eK
end aa.af.al.aB
end
end
end
section
section
section
namespace aa.af.al.aB
open Real
namespace eK
lemma aKi (x y : ℕ) (h : (x:ℝ) < y) : x < y := Nat.cast_lt.mp h
end eK
end aa.af.al.aB
end
end
end
section
section
section
namespace aa.af.al.aB
open Real
namespace eK
lemma nQ (x y : ℝ) (h : x = y) : x ≤ y := h.le
end eK
end aa.af.al.aB
end
end
end
section
section
section
namespace aa.af.al.aB
open Real
namespace eK
lemma nP (x y : ℝ) (h : x = y) : y ≤ x := h.ge
end eK
end aa.af.al.aB
end
end
end
section
section
section
section
namespace aa.af.Angle
open _root_.aa.af.Cone
variable {η R : ℝ}
private lemma share {x y z cX ds r : ℝ} (he : 0 < η)
    (hR : R ≤ η/24) (sP : R ≤ η^2/50)
    (x₁ : -η/8-R ≤ x) (x₂ : x ≤ -η/8+R)
    (y₁ : η/8-R ≤ y) (y₂ : y ≤ η/8+R)
    (z₁ : -R ≤ z) (z₂ : z ≤ R)
    (hr : 0 ≤ r) (heq : cX+ds=r) (hv : cX*x+ds*y=r*z) :
    cX ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ ds ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) := by
  have hy : η/6 ≤ y-x := by linarith
  have key : |cX-ds| ≤ r*η := by
    apply le_of_mul_le_mul_right ?_ (show 0 < y-x by linarith)
    rw [← abs_of_pos (show 0 < y-x by linarith)] 
    rw [← abs_mul, abs_of_pos (show 0 < y-x by linarith)]
    have e : (cX-ds)*(y-x) = r*(x+y-2*z) := by
      linear_combination -2 * hv + (x+y) * heq
    rw [e, abs_mul, abs_of_nonneg hr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr
    have ηhy := mul_le_mul_of_nonneg_left hy he.le
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at key
  constructor <;> constructor <;> linarith
lemma __pp53 : type_of% @share := @share
end aa.af.Angle
end
end
end
end
section
section
namespace aa.af.cw
open Submodule
variable {R : Type*}
variable [CommRing R]
section
variable {m n : ℕ}
section
variable {S : Type*}
variable [IdemCommSemiring S]
private lemma expand {a A A' : S} (h : A = A' + a) (k : ℕ) :
    A^(k+1) ≤ A'^(k+1) + a*A^k := by
  have h' : A' ≤ A := h ▸ le_self_add
  induction k with
  | zero => simp [h]
  | succ k ih =>
    rw [pow_succ, show A^(k+1)*A = A^(k+1)*A' + a*A^(k+1) by rw [mul_comm a, ← mul_add, h]]
    apply add_le _ le_add_self
    refine (mul_le_mul_left ih _).trans ?_
    rw [add_mul, ← pow_succ, mul_assoc, pow_succ A]
    exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right h' _) _)
lemma __pp54 : type_of% @expand := @expand
end
end
end aa.af.cw
end
end
section
section
namespace aa.af.cw
open Submodule
variable {R : Type*}
variable [CommRing R]
section
variable {m n : ℕ}
section
variable {S : Type*}
variable [IdemCommSemiring S]
private lemma step {A A' B B' C a b : S}
    (hA : A = A' + a) (hB : B = B' + b) (hab : a*b ≤ C)
    (ihA : A'^(n+1+1)*B ≤ A'^(n+1)*(C+a*B))
    (ihB : A^(n+1)*B' ≤ A^n*(C+b*A)) :
    A^(n+1+1)*B ≤ A^(n+1)*C := by
  have ha : a ≤ A := hA ▸ le_add_self
  have h' : A' ≤ A := hA ▸ le_self_add
  have H : A^(n+1)*(a*B) ≤ A^(n+1)*C := by
    rw [hB, mul_add, mul_add]
    apply add_le _ (mul_le_mul_right hab _)
    rw [mul_left_comm]
    refine (mul_le_mul_right ihB a).trans ?_
    rw [mul_left_comm, pow_succ, mul_assoc]
    apply mul_le_mul_right
    rw [mul_add, ← mul_assoc _ b, mul_comm (a*b)]
    exact add_le (mul_le_mul_left ha _) (mul_le_mul_right hab _)
  refine (mul_le_mul_left (expand hA (n+1)) B).trans ?_
  rw [add_mul, mul_comm a, mul_assoc]
  apply add_le _ H
  refine ihA.trans ((mul_le_mul_left (pow_le_pow_left' h' (n+1)) _).trans ?_)
  rw [mul_add]
  exact add_le le_rfl H
lemma __pp55 : type_of% @step := @step
end
end
end aa.af.cw
end
end
section
section
namespace aa.af.cw
open Submodule
variable {R : Type*}
variable [CommRing R]
section
variable {m n : ℕ}
section
variable {S : Type*}
variable [IdemCommSemiring S]
private lemma EY {A B C c D : S} {i j d : ℕ}
    (h : A^(n+1)*B ≤ A^n*C)
    (hA : A ≤ D) (hB : B ≤ D) (hC : c*C ≤ D)
    (h1 : 1 ≤ D) (hm : D*D ≤ D)
    (hd : d ≤ min (i-n) j) :
    c^d*(A^i*B^j) ≤ D := by
  induction d generalizing i j with
  | zero =>
    have hp (x : S) (hx : x ≤ D) (l : ℕ) : x^l ≤ D := by
      induction l with
      | zero => simpa only [pow_zero]
      | succ _ ih => rw [pow_succ]; exact (mul_le_mul' ih hx).trans hm
    rw [pow_zero, one_mul]
    exact (mul_le_mul' (hp _ hA i) (hp _ hB j)).trans hm
  | succ d ih =>
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ i by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    have hh := ih (i := n+u) (j := v) (by omega)
    rw [pow_add A] at hh
    rw [pow_succ c, pow_add A, pow_add B, pow_one, mul_mul_mul_comm _ (A^u)]
    refine (mul_le_mul_right (mul_le_mul_left h _) _).trans ?_
    refine le_of_eq_of_le ?_ ((mul_le_mul' hh hC).trans hm)
    ac_rfl
lemma __pp56 : type_of% @EY := @EY
end
end
end aa.af.cw
end
end
section
section
section
namespace aa.af.cw
open _root_.aa.aK.Arith _root_.aa.af.Cone _root_.aa.af.aG _root_.aa.af.Profile _root_.aa.af.aR _root_.aa.af.Degree Filter MeasureTheory Real
open scoped Topology
variable {K : Type}
variable [Field K]
variable [NumberField K]
variable {κ : ℝ}
variable (n : ℕ)
variable (t : ℝ)
private lemma xy : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
lemma __pp57 : type_of% @xy := @xy
end aa.af.cw
end
end
end
section
section
section
section
namespace aa.af.cw
open Filter Polynomial
private lemma q1 {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (x : A) (g : ℤ[X]) :
    f (aeval x g) = aeval (f x) g :=
  (aeval_algHom_apply f.toIntAlgHom x g).symm
lemma __pp58 : type_of% @q1 := @q1
end aa.af.cw
end
end
end
end
section
section
section
section
namespace aa.af.cw
open Filter Polynomial
private lemma Ep (p : Nat.Primes) (F : Type) [Field F] [Finite F] [CharP F p.val] :
    ∃ (g : ℤ[X]) (s : F → ℤ[X]), g.Monic ∧ 0 < g.natDegree ∧
      ∀ (R : Type) [CommRing R] (x : R), (p.val : R) = 0 → aeval x g = 0 →
        ∃ φ : F →+* R, ∀ y, aeval x (s y) = φ y := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  let := (ZMod.castHom (dvd_refl p.val) F).toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p.val) F
  have aJV := minpoly.monic pb.isIntegral_gen
  have ail : Function.Surjective (algebraMap ℤ (ZMod p.val)) := ZMod.intCast_surjective
  obtain ⟨g,hg,hd,hm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).mpr (fun _ => ail _)) aJV
  have yI (y : F) : ∃ f : ℤ[X], aeval pb.gen (f.map (algebraMap ℤ (ZMod p.val))) = y := by
    obtain ⟨r,-,hr⟩ := pb.exists_eq_aeval y
    obtain ⟨f,rfl⟩ := map_surjective _ ail r
    exact ⟨f,hr.symm⟩
  choose s hs using yI
  refine ⟨g,s,hm,hd.symm ▸ minpoly.natDegree_pos pb.isIntegral_gen,?_⟩
  intro R _ x hp hx
  let := (ZMod.castHom (ringChar.dvd hp) R).toAlgebra
  have he : aeval x (minpoly (ZMod p.val) pb.gen) = 0 := by
    rw [← hg, aeval_map_algebraMap, hx]
  refine ⟨(pb.lift _ he).toRingHom, fun y => ?_⟩
  have e := pb.lift_aeval _ he ((s y).map (algebraMap ℤ (ZMod p.val)))
  rw [hs, aeval_map_algebraMap] at e
  exact e.symm
lemma __pp59 : type_of% @Ep := @Ep
end aa.af.cw
end
end
end
end
section
section
section
section
namespace aa.af.cw
open Filter Polynomial
variable {B : Type}
variable [Field B]
variable [CharZero B]
variable {p : Nat.Primes}
variable (F : Type)
variable [Field F]
variable [Finite F]
omit [CharZero B] in
private lemma root {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (e : K →+* B) (g : ℤ[X]) (hd : 0 < g.natDegree) :
    ∃ x : B, aeval x g = 0 := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_aeval_eq_zero K g
    (natDegree_pos_iff_degree_pos.mp hd).ne'
  exact ⟨e y, by rw [← q1, hy, map_zero]⟩
lemma __pp60 : type_of% @root := @root
end aa.af.cw
end
end
end
end
section
section
section
section
namespace aa.af.Degree.cw
open _root_.OAI.Combinatorics
open Finset Real
open scoped BigOperators
section
variable {I : Type}
variable [Fintype I]
variable [DecidableEq I]
variable {X : I → Type}
variable [∀ i, Fintype (X i)]
variable [∀ i, Nonempty (X i)]
omit [∀ i, Nonempty (X i)] in
private lemma split (i : I) (f : X i → ℝ) (g : (∀ j : {j // j ≠ i}, X j) → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i) * g (fun j => x j)) =
      (𝔼 y, f y) * 𝔼 z, g z := by
  refine (Fintype.expect_equiv (Equiv.piSplitAt i X) _ (fun p => f p.1 * g p.2)
    (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp only [← mul_expect, ← expect_mul]
lemma __pp61 : type_of% @split := @split
end
end aa.af.Degree.cw
end
end
end
end
section
section
section
section
namespace aa.af.Degree.cw
open _root_.OAI.Combinatorics
open Finset Real
open scoped BigOperators
section
variable {I : Type}
variable [Fintype I]
variable [DecidableEq I]
variable {X : I → Type}
variable [∀ i, Fintype (X i)]
variable [∀ i, Nonempty (X i)]
private lemma nE (i : I) (f : X i → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i)) = 𝔼 y, f y := by
  simpa using split i f (fun _ => 1)
lemma __pp62 : type_of% @nE := @nE
end
end aa.af.Degree.cw
end
end
end
end
section
section
section
section
namespace aa.af.Degree.cw
open _root_.OAI.Combinatorics
open Finset Real
open scoped BigOperators
section
variable {I : Type}
variable [Fintype I]
variable [DecidableEq I]
variable {X : I → Type}
variable [∀ i, Fintype (X i)]
variable [∀ i, Nonempty (X i)]
private lemma p0 (μ v : I → ℝ) (f : ∀ i, X i → ℝ)
    (h : ∀ i, (𝔼 y, f i y) = μ i)
    (hv : ∀ i, (𝔼 y, f i y ^ 2) - μ i ^ 2 ≤ v i) :
    (𝔼 x : ∀ j, X j, |∑ i, f i (x i)|) ≤
      √((∑ i, μ i)^2 + ∑ i, v i) := by
  apply le_sqrt_of_sq_le
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun x : ∀ j, X j => |∑ i, f i (x i)|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Fintype.expect_const] at cs
  apply cs.trans
  rw [← sub_le_iff_le_add']
  simp only [sq, sum_mul_sum, expect_sum_comm, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · simpa only [sq, ← nE (X := X) i] using hv i
  · intro j _ hj
    let k : {j // j ≠ i} := ⟨j,hj⟩
    rw [sub_eq_zero]
    refine (split i (f i) (fun z => f j (z k))).trans ?_
    rw [h, nE (X := fun (j : {j // j ≠ i}) => X j) k (f j), h]
lemma __pp63 : type_of% @p0 := @p0
end
end aa.af.Degree.cw
end
end
end
end
section
section
section
section
namespace aa.af.iE
open Real Filter
open scoped Topology
variable {p : Nat.Primes}
lemma Xv (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
end aa.af.iE
end
end
end
end
section
section
section
section
namespace aa.af.iE
open Real Filter
open scoped Topology
variable {p : Nat.Primes}
lemma rE (p : Nat.Primes) : 0 < (p.val : ℝ) := zero_lt_one.trans (Xv p)
end aa.af.iE
end
end
end
end
section
section
section
section
namespace aa.af.iE
open Real Filter
open scoped Topology
variable {p : Nat.Primes}
lemma qV (p : Nat.Primes) : 0 < log p.val := log_pos (Xv p)
end aa.af.iE
end
end
end
end
section
section
section
section
namespace aa.af.iE
open Real _root_.NumberField _root_.aa.aK.Arith Filter
open _root_.aa.af.Cone _root_.aa.af.aG _root_.aa.af.a1 _root_.aa.af.Profile _root_.aa.af.Spectral
open scoped Classical
variable {K : Type}
variable [Field K]
variable [NumberField K]
open scoped Topology
private lemma EC (c : ℝ) {x y : ℝ} (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε * c) : x ≤ y :=
  le_of_forall_pos_le_add fun _ ha => by
    simpa [div_mul_cancel₀ _ hc.ne'] using h _ (div_pos ha hc)
lemma __pp64 : type_of% @EC := @EC
end aa.af.iE
end
end
end
end
section
section
section
section
namespace aa.af
open Real MeasureTheory _root_.aa.af.Profile
open scoped Classical
namespace ej
lemma p_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
end ej
end aa.af
end
end
end
end
section
section
section
section
namespace aa.af
open Real MeasureTheory _root_.aa.af.Profile
open scoped Classical
namespace ej
lemma G6 (p : Nat.Primes) : 0 < log p.val :=
  log_pos (by exact_mod_cast p.property.one_lt)
end ej
end aa.af
end
end
end
end
section
section
section
section
namespace aa.af.Gauss
open _root_.aa.af.Cone _root_.aa.bz _root_.aa.aK.Tensor
variable {A K ν X : Type}
variable [Field A]
variable [Field K]
variable {i : K →+* A}
private lemma H3 (m n : ℕ) (h : m ≠ n) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ m = -(z ^ n) := by
  wlog h' : n < m generalizing m n
  · obtain ⟨z,hz,e⟩ := this n m h.symm ((le_of_not_gt h').lt_of_ne h)
    exact ⟨_,hz,by rw [e, neg_neg]⟩
  have hn : 0 < m - n := by omega
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hn
  refine ⟨z, ?_, ?_⟩
  · apply (pow_left_inj₀ (norm_nonneg z) zero_le_one hn.ne').mp
    rw [← norm_pow, e]; simp
  · rw [← Nat.sub_add_cancel h'.le, pow_add, e, neg_one_mul]
lemma __pp65 : type_of% @H3 := @H3
end aa.af.Gauss
end
end
end
end
section
section
section
namespace aa.af.Gauss
open _root_.aa.bz _root_.NumberField _root_.aa.aK.Arith _root_.aa.aK.Tensor
open scoped BigOperators
variable {A K E X : Type}
variable [Field K]
variable [NumberField K]
variable [Field E]
variable [NumberField E]
variable [Field A]
variable [CharZero A]
variable [Algebra.IsAlgebraic ℚ A]
private lemma down [Finite X] (i : K →+* A) (T : X → A) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E)
      (j : K →+* E) (k : E →+* A) (U : X → E), i = k.comp j ∧ T = k ∘ U := by
  let := i.toAlgebra
  let E := IntermediateField.adjoin K (Set.range T)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsIntegral.isIntegral (R := ℚ) y).tower_top)
  exact ⟨E, inferInstance, NumberField.of_module_finite K _, algebraMap _ _,
    E.val.toRingHom, fun x => ⟨T x, IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩⟩, rfl,rfl⟩
lemma __pp66 : type_of% @down := @down
end aa.af.Gauss
end
end
end
section
section
section
namespace aa.af.Gauss
open _root_.aa.bz _root_.NumberField _root_.aa.aK.Arith _root_.aa.aK.Tensor
open scoped BigOperators
variable {A K E X : Type}
variable [Field K]
variable [NumberField K]
variable [Field E]
variable [NumberField E]
variable [Field A]
variable [CharZero A]
variable [Algebra.IsAlgebraic ℚ A]
lemma alv (a : A) :
    (Set.range (fun σ : A →+* ℂ => σ a)).Finite := by
  obtain ⟨F,_,_,_,k,U,_,h⟩ := down (algebraMap ℚ A) (fun _ : Unit => a)
  apply (Set.finite_range (fun σ : F →+* ℂ => σ (U ()))).subset
  rintro _ ⟨σ,rfl⟩
  exact ⟨σ.comp k, congrArg σ (congrFun h ()).symm⟩
end aa.af.Gauss
end
end
end
