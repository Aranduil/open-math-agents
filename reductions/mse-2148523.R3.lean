import OMAStatements.S_mse_2148523
/- Adapted from Siddhartha Mahajan, suranyi-lean (4bed305b), Apache-2.0.
   https://github.com/Siddhartha-Mahajan/suranyi-lean
   Modified for Mathlib on Lean 4.33.1 and the consecutive product statement. -/
namespace OMA.R_mse_2148523_R3

/- Spectral and prime estimates adapted from openai/math (d8a83e95), Apache-2.0.
   Express the two sides of the spectral inequality as pairs of real numbers. -/
open Real NumberField IsDedekindDomain MeasureTheory Filter
open scoped Matrix BigOperators Classical
lemma spectralPairs : ∃ S : Set (ℝ × ℝ), ∀ z, z ∈ S ↔
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (_ : IsTotallyComplex K),
    let V := HeightOneSpectrum (𝓞 K)
    let p := fun v : V => Ideal.absNorm (v.asIdeal.under ℤ)
    let d := fun v : V => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ
    let a := fun (v : V) (x : K) => (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (d v : ℝ)⁻¹
    let wt := fun v : V => (d v : ℝ) / Module.finrank ℚ K
    let J := Fin 2
    ∃ (l h : ℝ) (x : J → 𝓞 K) (A : V → Matrix J J ℤ) (w c e : V → ℝ)
      (m : ℕ) (L : Matrix (Fin m ⊕ J) J (𝓞 K)) (slot : Gal(K/ℚ) → Fin m ⊕ J),
    let b := 1/l-1/h
    let q := h/l
    let cross := fun (v : V) (u : J → K) => (A v 0 0 : K)*u 1 - A v 0 1*u 0
    let X := fun i => (x i : K)
    let M := fun σ : K →+* ℂ => let T := L.map fun y => σ y; 1 + Tᴴ * T
    let fee := fun (v : V) (σ : K →+* ℂ) =>
      let r : J → ℂ := fun i => A v 0 i
      log ‖(M σ).det‖ / 4 + log ‖(r ᵥ* (M σ)⁻¹) ⬝ᵥ r‖ / 2
    0 < l ∧ l < h ∧ x ≠ 0 ∧
    (∀ v, (A v).det = 1 ∧ 0 ≤ w v ∧ 0 ≤ c v ∧ e v ≤ c v) ∧
    (∀ v, letI : Fact (p v).Prime := ⟨Nat.absNorm_under_prime _⟩
          let y := X 0 * A v 1 1 - X 1 * A v 1 0
          y ≠ 0 ∧ ∃ f : ∃ φ : K →+* PadicAlgCl (p v), ∀ t, ‖φ t‖ = a v t,
          let r := f.choose (cross v X / y)
          ‖r‖ ≤ (p v : ℝ) ^ (-(c v / log (p v))) ∧
          ∀ D : PadicAlgCl (p v) → ℂ_[p v],
            (∀ u t, ‖D (u+t) - D u - D t‖ ≤ max ‖u‖ ‖t‖) →
            (∀ u t, ‖D (u*t) - u * D t - t * D u‖ ≤ ‖u‖ * ‖t‖) →
              ‖D r‖ ≤ (p v : ℝ) ^ (-(e v / log (p v)))) ∧
    (∃ ρ > b, ∀ u : J → K, u ≠ 0 →
      ρ ≤ ∑ᶠ v, wt v * (if cross v u = 0 then -w v/2 else w v/2)) ∧
    {v | ¬ (w v = 0 ∧ c v = 0 ∧ e v = 0)}.Finite ∧
    (∀ τ i, L (slot τ) i = τ (x i : K)) ∧ (∀ i j, L (.inr i) j = 0) ∧
    z = ((∑ᶠ v, wt v *
      ((∫ u in Set.Ico l h, min (w v) (min (2*c v/u-w v) (e v/u)) ∂(volume.map exp)) +
        2*b*(-log (max (a v (X 0)) (a v (X 1)))) - w v * 𝔼 σ, fee v σ)),
      b * ((𝔼 σ, log ‖(M σ).det‖ / 2) + 2 * log q +
        4 * ((1-eulerMascheroniConstant+q/(q-1)*log q-log (q-1))/2-log (2*π*exp 1)/2))) := by
  exact ⟨_, fun _ => Iff.rfl⟩

lemma finite_log_le (x : ℝ) : {p : Nat.Primes | log p.val ≤ x}.Finite := by
  refine ((Set.finite_Iic ⌊exp x⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
  intro p (hp : log p.val ≤ x)
  exact Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hp)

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
  (∀i:K→+*ℂ,∃E,C E∧‖WithLp.toLp 2 (i∘E)‖≤exp (n*a i))∧∃E,C E∧∃(k:ℤ)(m:ℕ),Odd m∧(2:ℝ)^(-k)≤exp (n*b)∧∀x,IsIntegral ℤ (E x*2^(-k)*m)) ∧ ((∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, |(∑ p∈(finite_log_le x).toFinset,log p.val)-exp x|≤exp (x-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∀y:ℝ,x≤y→∀s:Finset Nat.Primes, (∀p:Nat.Primes,x<log p.val→log p.val<y→p∈s)→ (∀p∈s,x≤log p.val∧log p.val≤y)→ |(∑ p∈s,log p.val/p.val)-(y-x)|≤exp (-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∃p:Nat.Primes,x<log p.val∧log p.val<x+exp (-c*√x)))

def H2 : Prop :=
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
  (∀i:K→+*ℂ,∃E,C E∧‖WithLp.toLp 2 (i∘E)‖≤exp (n*a i))∧∃E,C E∧∃(k:ℤ)(m:ℕ),Odd m∧(2:ℝ)^(-k)≤exp (n*b)∧∀x,IsIntegral ℤ (E x*2^(-k)*m)) → ((∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, |(∑ p∈(finite_log_le x).toFinset,log p.val)-exp x|≤exp (x-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∀y:ℝ,x≤y→∀s:Finset Nat.Primes, (∀p:Nat.Primes,x<log p.val→log p.val<y→p∈s)→ (∀p∈s,x≤log p.val∧log p.val≤y)→ |(∑ p∈s,log p.val/p.val)-(y-x)|≤exp (-c*√x))∧ (∃c:ℝ,0<c∧∀ᶠ x:ℝ in atTop, ∃p:Nat.Primes,x<log p.val∧log p.val<x+exp (-c*√x))) → (∀ z ∈ spectralPairs.choose, z.1 ≤ z.2)

def H3 : Prop :=
  ∀ A B k : ℕ, 2 ≤ A → A ≤ B →
    ((k = 2 ∧ A ≤ 45000) ∨ (k = 4 ∧ A ≤ 15000) ∨ (k ∈ [3,6,9,12,15] ∧ A ≤ 6000) ∨ (k ∈ [7,10,13] ∧ A ≤ 10000) ∨
      (k ∈ [5,8,11,14] ∧ A ≤ 11000)) →
    A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) → A = 6 ∧ B = 7 ∧ k = 3

def H4 : Prop :=
  (∀ z ∈ spectralPairs.choose, z.1 ≤ z.2) →
    ∀ A B C : ℕ, 2 ≤ A → A ≤ B → B + 2 ≤ C → A.factorial * B.factorial = C.factorial →
    let k := C - B
    A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) ∧
    ((k = 2 ∧ A ≤ 45000) ∨ (k = 4 ∧ A ≤ 15000) ∨ (k ∈ [3,6,9,12,15] ∧ A ≤ 6000) ∨ (k ∈ [7,10,13] ∧ A ≤ 10000) ∨
      (k ∈ [5,8,11,14] ∧ A ≤ 11000))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_2148523.main := by
  intro inputs spectral sieve cut n a k hna hk hp
  have fact (m : ℕ) : (∏ i ∈ Finset.range m, (a + i)) * (a - 1).factorial =
      (a - 1 + m).factorial := by
    have h := Nat.factorial_mul_ascFactorial (a - 1) m
    rw [Nat.ascFactorial_eq_prod_range, show a - 1 + 1 = a from by omega] at h
    exact (mul_comm _ _).trans h
  have e := fact k
  rw [hp] at e
  have h2 : 2 ≤ n := by
    by_contra! hn
    have one : n.factorial = 1 := by interval_cases n <;> decide
    rw [one, one_mul] at e
    have lt := Nat.factorial_lt_of_lt (show 0 < a - 1 + 1 by omega)
      (show a - 1 + 1 < a - 1 + k by omega)
    exact (Nat.lt_irrefl _ ((Nat.factorial_le (show a - 1 ≤ a - 1 + 1 by omega)).trans_lt
      (lt.trans_eq e.symm)))
  obtain ⟨he, h⟩ := cut (spectral inputs.1 inputs.2) n (a - 1) (a - 1 + k) h2
    (by omega) (by omega) e
  exact (sieve n (a - 1) _ h2 (by omega) h he).1

end OMA.R_mse_2148523_R3
