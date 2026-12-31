import OMAStatements.S_mse_511378_c2
import Mathlib

/- 奇数点 ζ 值的代数独立性部分改编自 OpenAI 的 openai/math（Apache-2.0）。
   将张量估计与周期矩阵的稳定性合并在同一归约中，再取奇数点 3。 -/
open Filter Function Matrix
open scoped Classical
namespace OMA.R_mse_511378_c2_R1

/- 取满足平移矩阵估计的最小代价指数。无可行指数时，代价取 ⊤。
   估计来自 OpenAI, openai/math, Drive/Defs.lean，已改写为矩阵和向量对。 -/
set_option maxHeartbeats 2000000 in
theorem leastCost
    (K : IntermediateField ℚ ℂ) (I : Type) [DecidableEq I] [Fintype I]
    (P : GL I ℂ)
    :
    letI fp0 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
    ∀ (g : (K.comap (algebraicClosure ℚ ℂ).val).fixingSubgroup →*
      GL I (∀ p : Nat.Primes, @PadicInt p.val ⟨p.2⟩))
    (k : ℕ),
    let Q := algebraicClosure ℚ ℂ
    letI fp (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
    let Z := ∀ p : Nat.Primes, ℤ_[p.val]
    let G := (K.comap Q.val).fixingSubgroup
    let A (R : Type) [CommRing R] := GL I R × (I → R)
    let mul {R : Type} [CommRing R] (x y : A R) :=
      (x.1 * y.1, x.1.val *ᵥ y.2 + x.2)
    let inv {R : Type} [CommRing R] (x : A R) :=
      (x.1⁻¹, -(x.1⁻¹.val *ᵥ x.2))
    let coords {R : Type} [CommRing R] (x : A R) (b : Bool × ((I × I) ⊕ I)) :=
      let y := if b.1 then inv x else x
      b.2.elim (uncurry y.1.val) y.2
    let changeRing {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) (x : A R) :=
      (GeneralLinearGroup.map h x.1, h ∘ x.2)
    let transform (x : A ℤ) :=
      mul (mul (P, 0) (changeRing (Int.castRingHom ℂ) x)) (inv (P, 0))
    let costs : Set ℕ := {c | 2 ≤ c ∧
      ∀ (n a : ℕ) [NeZero n], 2 ≤ n → 2 ≤ a → ∀ r : Z →+* ZMod n,
      ∃ (H : Type) (_ : DecidableEq H) (_ : Fintype H) (_ : Nonempty H)
        (x : H → A (ZMod n)) (o : G →* Equiv.Perm H)
        (m : (I → ℤ) → Equiv.Perm H) (l : ℕ) (w : ℕ → H → A ℤ),
        Fintype.card H ≤ (n * a)^c ∧
        (∀ b, 2 ≤ b → b ≤ a → ∀ h j, (coords (w b h) j).natAbs ≤ b^c) ∧
        (∀ s h, x (o s h) = mul (GeneralLinearGroup.map r (g s),0) (x h)) ∧
        (∀ v h, x (m v h) = mul (1, fun i => (v i : ZMod n)) (x h)) ∧
        (∀ v z, m (v+z) = m v * m z) ∧
        ∀ (J : Type) [DecidableEq J] [Fintype J] (d u : ℕ) (p : A ℂ → Matrix J J ℂ),
        2 ≤ d → (n*d*a)^c ≤ u → l ≤ u →
        p (1,0) = 1 → (∀ y z, p (mul y z) = p y * p z) →
        (Fintype.card J : ℝ) ≤ Real.exp d →
        (∀ i j, ∃ b : MvPolynomial (Bool × ((I × I) ⊕ I)) ℤ, b.totalDegree ≤ d ∧
          (∑ v ∈ b.support, ‖b.coeff v‖) ≤ Real.exp d ∧ ∀ y,
          MvPolynomial.aeval (coords y) b = p y i j) →
        let D := (H × Fin u) × J
        let B := {v : I → ℤ // ∀ i, (v i).natAbs ≤ a}
        let N (t : ℝ) (M : Matrix D D ℂ) := ∀ i j, ‖M i j‖ ≤ Real.exp t
        ∃ M : B → Matrix D D Q,
          (∀ v (s : G) h b j h' b' j',
            s.val (M v ((h,b),j) ((h',b'),j')) =
            M v ((o s h,b),j) ((o s h',b'),j')) ∧
          (let y := fun z : Option (B × D × D) => Option.elim z (1 : Q)
             (fun t => M t.1 t.2.1 t.2.2)
           let F := IntermediateField.adjoin ℚ (Set.range y)
           (if h : (Set.range y).Finite ∧ NumberField F then
              letI : NumberField F := h.2
              Height.logHeight (fun i => (⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩ : F)) /
                Module.finrank ℚ F
            else 0) ≤ c * u * Real.log ((n : ℝ) * d * a)) ∧
          (∀ v, N (-((k : ℝ)*u)) ((M v).map Q.val - Matrix.of fun ((h,b),j) ((r,t),q) =>
            if h = m v.val r ∧ b = t then p (transform (1,v.val)) j q else 0)) ∧
          ∀ (v : B) (b : ℕ), 2 ≤ b → b ≤ a → (∀ j, (v.val j).natAbs ≤ b) →
          let W := fun h => mul (inv (changeRing (Int.castRingHom (ZMod n)) (w b h))) (x h)
          ∃ R : Matrix D D ℂ,
            (∀ h i r j, ∃ z : ℂ, (z ≠ 0 → W h = W r) ∧
              ∀ y q, R ((h,i),y) ((r,j),q) = z * p (transform (mul (w b h) (inv (w b r)))) y q) ∧
            ∃ S : Matrix D D ℂ, (S.rank : ℝ) ≤ Fintype.card D / (b : ℝ) ∧
              N (-((b : ℝ)*u)) ((M v).map Q.val - R - S)}
    ∃ t : WithTop ℕ, (∀ c ∈ costs, t ≤ ↑c) ∧ (t = ⊤ ∨ ∃ c ∈ costs, t = ↑c) := by
  classical
  intro g k Q Z G A mul inv coords changeRing transform costs
  by_cases h : ∃ c, c ∈ costs
  · refine ⟨↑(Nat.find h), ?_, Or.inr ⟨_, Nat.find_spec h, rfl⟩⟩
    intro c hc
    exact WithTop.coe_le_coe.mpr (Nat.find_min' h hc)
  · exact ⟨⊤, fun c hc => (h ⟨c, hc⟩).elim, Or.inl rfl⟩

def H1 : Prop :=
  (let Q := algebraicClosure ℚ ℂ
  letI fp (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
  let Z := ∀ p : Nat.Primes, ℤ_[p.val]
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (I : Type) [DecidableEq I] [Fintype I]
    (P : GL I ℂ) (g : (K.comap Q.val).fixingSubgroup →* GL I Z),
    (∀ k, (leastCost K I P g k).choose ≠ ⊤) → Continuous g →
    ∀ b : MvPolynomial (I × I) K, MvPolynomial.aeval (uncurry P.val) b = 0 →
    ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) s,
    MvPolynomial.aeval (uncurry (P * GeneralLinearGroup.map (e.comp (Pi.evalRingHom _ p)) (g s)).val) b = 0) →
  AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3))

def H2 : Prop :=
  (∀ (I X Y Z:Type) [Fintype I] [Fintype X] [Fintype Y] [Fintype Z] [Nonempty I] [Nonempty X] [Nonempty Y] (a:X→ X→ Z) (g v t c r l:ℝ),
  let b (T:Type) [Fintype T] := Real.logb 2 (Fintype.card T)
  let m:=b X+b Y
  let n:=b I+m
  (∀ w,Injective fun x=>a x w)→ (∀ x,Injective (a x))→ b Z≤b X+c→ 0<g→ g≤1/10→ 0≤v→ 0≤t→ 10≤c→ 1000*c≤g * (b X+2*b Y-v-2*t)→ c≤r→ g * m≤r→ r≤l→ n≤l→ 
  let A:=I×X×Y
  let B:=Z×Y
  let W:=X×Y
  let D:=A×B
  let E:=A×W
  let h:=fun (d:D) (e:E)=>let ((i,w,j),x,y):=e;if d=((i,w,y),a x w,j) then (1:ℤ) else 0
  ∃ k:ℕ,0<k∧ ∃ f:(Fin k→ D×E)→ ℤ,(∀ i,|(f i:ℝ)|≤(2:ℝ)^(r^20*l*k))∧ 
  (∑ i, f i*∏ j,h (i j).1 (i j).2)≠0∧ 
  ∀ (K:Type) [Field K] [CharZero K] (S:Type) [Fintype S] (P U V:S→ Type) [∀ i,Fintype (P i)] [∀ i,Fintype (U i)] [∀ i,Fintype (V i)] (M:S→ Matrix D E K) (N T:Matrix D E K),
  (Fintype.card S:ℝ)≤2^v→ (∀ i,(Fintype.card (U i):ℝ)≤2^t∧ 2*√g * b (V i)≤c∧ b (V i)≤l)→ 
  (∑ i, (Fintype.card (P i):ℝ)*Fintype.card (U i))≤2^(n+c)→ 
  (∀ i,∃(p q:A→ P i→ U i→ K) (d:P i→ P i→ V i→ K) (e:B→ W→ U i→ U i→ V i→ K),∀ z w x y,M i (z,w) (x,y)= ∑ a,∑ b,∑ j,∑ u,∑ v,p x a j*q z b u*d a b v*e w y j u v)→ 
  (N.rank:ℝ)≤2^(n+m-1000*r)→ ∀ j:ℕ,(j:ℝ)≤1/r^5*k→ 
  ∑ i, (f i:K)*(∏ u,let x:=i u;Polynomial.C (((∑ s,M s)+N) x.1 x.2)+Polynomial.X*Polynomial.C (T x.1 x.2)).coeff j=0) →
  let Q := algebraicClosure ℚ ℂ
  letI fp (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
  let Z := ∀ p : Nat.Primes, ℤ_[p.val]
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (I : Type) [DecidableEq I] [Fintype I]
    (P : GL I ℂ) (g : (K.comap Q.val).fixingSubgroup →* GL I Z),
    (∀ k, (leastCost K I P g k).choose ≠ ⊤) → Continuous g →
    ∀ b : MvPolynomial (I × I) K, MvPolynomial.aeval (uncurry P.val) b = 0 →
    ∀ (p : Nat.Primes) (e : ℤ_[p.val] →+* ℂ) s,
    MvPolynomial.aeval (uncurry (P * GeneralLinearGroup.map (e.comp (Pi.evalRingHom _ p)) (g s)).val) b = 0

def H3 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
      let F := fun b : ℕ => Fin (2 ^ b)
      ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
        (a b c d : ∀ i, F w → F (u i) → F (v i) → ℤ),
        r ≤ 2 ^ (w / D) ∧ (∀ i, u i + v i ≤ w) ∧
        (∀ i, |e i| ≤ (C * w : ℕ) ∧
          (∀ x j k, |a i x j k| ≤ 2 ^ (C * w)) ∧
          (∀ x j k, |b i x j k| ≤ 2 ^ (C * w)) ∧
          (∀ x j k, |c i x j k| ≤ 2 ^ (C * w)) ∧
          (∀ x j k, |d i x j k| ≤ 2 ^ (C * w))) ∧
        ∀ x y z t : F w, ∃ q : ℤ,
          |(if x = z ∧ y = t then (1 : ℝ) else 0) -
            (∑ i, (2 : ℝ) ^ (e i) * ↑(∑ j, ∑ k, ∑ l, ∑ m,
              a i x j m * b i y j l * c i z k l * d i t k m : ℤ)) -
            2 ^ (A * w) * q| ≤ (2 ^ (A * w))⁻¹

def H4 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop, let F := fun b : ℕ => Fin (2 ^ b); ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ) (a b c d : ∀ i, F w → F (u i) → F (v i) → ℤ), r ≤ 2 ^ (w / D) ∧ (∀ i, u i + v i ≤ w) ∧ (∀ i, |e i| ≤ (C * w : ℕ) ∧ (∀ x j k, |a i x j k| ≤ 2 ^ (C * w)) ∧ (∀ x j k, |b i x j k| ≤ 2 ^ (C * w)) ∧ (∀ x j k, |c i x j k| ≤ 2 ^ (C * w)) ∧ (∀ x j k, |d i x j k| ≤ 2 ^ (C * w))) ∧ ∀ x y z t : F w, ∃ q : ℤ, |(if x = z ∧ y = t then (1 : ℝ) else 0) - (∑ i, (2 : ℝ) ^ (e i) * ↑(∑ j, ∑ k, ∑ l, ∑ m, a i x j m * b i y j l * c i z k l * d i t k m : ℤ)) - 2 ^ (A * w) * q| ≤ (2 ^ (A * w))⁻¹) →
     ∀ (I X Y Z:Type) [Fintype I] [Fintype X] [Fintype Y] [Fintype Z] [Nonempty I] [Nonempty X] [Nonempty Y] (a:X→ X→ Z) (g v t c r l:ℝ),
     let b (T:Type) [Fintype T] := Real.logb 2 (Fintype.card T)
     let m:=b X+b Y
     let n:=b I+m
     (∀ w,Injective fun x=>a x w)→ (∀ x,Injective (a x))→ b Z≤b X+c→ 0<g→ g≤1/10→ 0≤v→ 0≤t→ 10≤c→ 1000*c≤g * (b X+2*b Y-v-2*t)→ c≤r→ g * m≤r→ r≤l→ n≤l→ 
     let A:=I×X×Y
     let B:=Z×Y
     let W:=X×Y
     let D:=A×B
     let E:=A×W
     let h:=fun (d:D) (e:E)=>let ((i,w,j),x,y):=e;if d=((i,w,y),a x w,j) then (1:ℤ) else 0
     ∃ k:ℕ,0<k∧ ∃ f:(Fin k→ D×E)→ ℤ,(∀ i,|(f i:ℝ)|≤(2:ℝ)^(r^20*l*k))∧ 
     (∑ i, f i*∏ j,h (i j).1 (i j).2)≠0∧ 
     ∀ (K:Type) [Field K] [CharZero K] (S:Type) [Fintype S] (P U V:S→ Type) [∀ i,Fintype (P i)] [∀ i,Fintype (U i)] [∀ i,Fintype (V i)] (M:S→ Matrix D E K) (N T:Matrix D E K),
     (Fintype.card S:ℝ)≤2^v→ (∀ i,(Fintype.card (U i):ℝ)≤2^t∧ 2*√g * b (V i)≤c∧ b (V i)≤l)→ 
     (∑ i, (Fintype.card (P i):ℝ)*Fintype.card (U i))≤2^(n+c)→ 
     (∀ i,∃(p q:A→ P i→ U i→ K) (d:P i→ P i→ V i→ K) (e:B→ W→ U i→ U i→ V i→ K),∀ z w x y,M i (z,w) (x,y)= ∑ a,∑ b,∑ j,∑ u,∑ v,p x a j*q z b u*d a b v*e w y j u v)→ 
     (N.rank:ℝ)≤2^(n+m-1000*r)→ ∀ j:ℕ,(j:ℝ)≤1/r^5*k→ 
     ∑ i, (f i:K)*(∏ u,let x:=i u;Polynomial.C (((∑ s,M s)+N) x.1 x.2)+Polynomial.X*Polynomial.C (T x.1 x.2)).coeff j=0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_511378_c2.main := by
  intro hOdd hPeriod hDiag hTensor
  have indep := hOdd (hPeriod (hTensor hDiag))
  have ht := indep.transcendental (some 0)
  change Transcendental (algebraicClosure ℚ ℂ) (riemannZeta (2 * ((0 : ℕ) : ℂ) + 3)) at ht
  norm_num at ht
  have hz : riemannZeta 3 = (OMA.S_mse_511378_c2.zetaThree : ℂ) := by
    have h := zeta_nat_eq_tsum_of_gt_one (show 1 < (3 : ℕ) by decide)
    norm_num only [Nat.cast_ofNat] at h
    have hs := Real.summable_one_div_nat_pow.mpr (show 1 < (3 : ℕ) by decide)
    have he : (∑' n : ℕ, 1 / (n : ℝ) ^ 3) = OMA.S_mse_511378_c2.zetaThree := by
      simpa [OMA.S_mse_511378_c2.zetaThree] using hs.tsum_eq_zero_add
    rw [h, ← he, Complex.ofReal_tsum]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hz] at ht
  have hq : Transcendental ℚ (OMA.S_mse_511378_c2.zetaThree : ℂ) :=
    ht.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have hr : Transcendental ℚ OMA.S_mse_511378_c2.zetaThree :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp hq
  have hi : Transcendental ℤ OMA.S_mse_511378_c2.zetaThree :=
    hr.restrictScalars (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
  intro P hP _ h
  exact hi ⟨P, hP, h⟩

end OMA.R_mse_511378_c2_R1
