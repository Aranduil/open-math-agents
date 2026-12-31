import OMAReductions.R_RiemannZetaValues_irrational_eleven_R3_H3_R1
import Mathlib

open scoped Classical Kronecker
open Filter Function Matrix
open OMA.R_RiemannZetaValues_irrational_eleven_R3_H3_R1
namespace OMA.R_RiemannZetaValues_irrational_eleven_R3_H3_R1_H2_R1

/- 解析分离函数的最小多项式增长次数。 -/
set_option maxHeartbeats 1000000 in
theorem separationDegree (A : Finset ℂ) :
      let U : Set ℂ := (A : Set ℂ)ᶜ
      letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
        (A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two))
      let pt (z : ℂ) : U := if h : z ∈ U then ⟨z,h⟩ else Classical.ofNonempty
      let leg (x : U) : Path.Homotopic.Quotient (pt 0) x :=
        .mk (PathConnectedSpace.somePath _ _)
      let seg (x y : U) : Path.Homotopic.Quotient x y :=
        if h : segment ℝ (x : ℂ) y ⊆ U then
          .mk { toFun := fun b => ⟨Path.segment (x : ℂ) y b,
                   h (Path.range_segment (x : ℂ) y ▸ Set.mem_range_self b)⟩
                continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
                source' := Subtype.ext (Path.source _)
                target' := Subtype.ext (Path.target _) }
        else (leg x).symm.trans (leg y)
      ∀ (S : U → Type) (T : ∀ {x y}, Path.Homotopic.Quotient x y → S x ≃ S y)
        (x : U) (s : S x),
      let degrees : Set ℕ := {d | ∃ F : ∀ y, S y → ℂ,
        F x s = 1 ∧ (∀ i, i ≠ s → F x i = 0) ∧
        (∀ y i, AnalyticAt ℂ (fun z => F _ (T (seg y (pt z)) i)) (y : ℂ)) ∧
        ∃ B : ℝ, 0 < B ∧ ∀ y i, ‖F y i‖ ≤ B * (1 + ‖(y : ℂ)‖) ^ d}
      ∃ n : WithTop ℕ, (∀ d ∈ degrees, n ≤ ↑d) ∧ (n = ⊤ ∨ ∃ d ∈ degrees, n = ↑d) := by
  intro U pt leg seg S T x s degrees
  by_cases h : ∃ d, d ∈ degrees
  · refine ⟨↑(Nat.find h), ?_, Or.inr ⟨_,Nat.find_spec h,rfl⟩⟩
    intro d hd
    exact WithTop.coe_le_coe.mpr (Nat.find_min' h hd)
  · exact ⟨⊤,fun d hd => (h ⟨d,hd⟩).elim,Or.inl rfl⟩

/- 在穿孔复平面上，取可行步长（截断至 1）的上确界。
   级数与路径传输的定义改写自 OpenAI openai/math, Curves/Continuation/Spec.lean。 -/
set_option maxHeartbeats 1800000 in
theorem bestStep (R k : ℝ) :
    let steps : Set ℝ := {δ | 0 < δ ∧
      ∀ t : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ X : ℝ in atTop, ∀ (m : ℕ), X^20 ≤ m → ∀ (A : Finset ℂ),
      100 ≤ R → A.card ≤ R → (∀ a ∈ A, ‖a‖ ≤ R / 4) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → 4 / R ≤ dist a b) →
      ∀ (I J K : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
      let U : Set ℂ := (A : Set ℂ)ᶜ
      letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
        (A.finite_toSet.countable.isPathConnected_compl_of_one_lt_rank
          (by rw [Complex.rank_real_complex]; exact_mod_cast Nat.one_lt_two))
      let pt (z : ℂ) : U := if h : z ∈ U then ⟨z,h⟩ else Classical.ofNonempty
      let leg (x : U) : Path.Homotopic.Quotient (pt 0) x :=
        .mk (PathConnectedSpace.somePath _ _)
      let seg (x y : U) : Path.Homotopic.Quotient x y :=
        if h : segment ℝ (x : ℂ) y ⊆ U then
          .mk { toFun := fun b => ⟨Path.segment (x : ℂ) y b,
                   h (Path.range_segment (x : ℂ) y ▸ Set.mem_range_self b)⟩
                continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
                source' := Subtype.ext (Path.source _)
                target' := Subtype.ext (Path.target _) }
        else (leg x).symm.trans (leg y)
      let core (r : ℝ) (x : U) := ‖(x : ℂ)‖ ≤ r ∧ ∀ a ∈ A, 1 / r ≤ dist (x : ℂ) a
      let edge (r : ℝ) (x y : U) := core r x ∧ core r y ∧
          (∀ a ∈ A, dist x y ≤ dist (x : ℂ) a / 2) ∧
          (∀ a ∈ A, dist x y ≤ dist (y : ℂ) a / 2)
      let sm {ι κ : Type} (h : ℝ) (D : Matrix ι κ ℂ) := ∀ i j, ‖D i j‖ ≤ Real.exp h
      ∀ T : ∀ {x y : U}, Path.Homotopic.Quotient x y → Matrix I I ℂ,
      (∀ x, T (.refl x) = 1) →
      (∀ {x y z : U} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
        T (p.trans q) = T q * T p) →
      (∀ (x : U) i j, AnalyticAt ℂ (fun z => T (seg x (pt z)) i j) (x : ℂ)) →
      (∀ (x : U) i j, AnalyticAt ℂ (fun z => T (seg (pt z) x) i j) (x : ℂ)) →
      ∀ z : ℕ → U, (∀ i ≤ t, core R (z i)) → (∀ i < t, dist (z i) (z (i+1)) ≤ δ) →
      ∀ (a : Matrix I J ℂ) (b : Matrix K I ℂ),
      (Fintype.card I : ℝ) ≤ Real.exp (m / X^20) →
      (∀ x y, edge (Real.exp (X^20)) x y → sm (m / X^20) (T (seg x y))) →
      sm (m / X^20) a → sm (m / X^20) b →
      let walk := Nat.rec (motive := fun n => (v : ℕ → U) → Path.Homotopic.Quotient (v 0) (v n))
        (fun v => .refl (v 0)) (fun n w v => (seg (v 0) (v 1)).trans (w (fun i => v (i+1))))
      let len : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) m (fun _ v => 2*v)
      let shift (l n : ℕ) (d : ℂ) : Matrix (Fin l) (Fin n) ℂ :=
        Matrix.of fun i j => (Polynomial.taylor d (Polynomial.X ^ (j : ℕ))).coeff i
      let tau := Nat.rec (motive := fun n => (ℕ → ℂ) → Matrix (Fin m) (Fin (len n)) ℂ)
        (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ))
        (fun n w v => w (fun i => v (i+1)) * shift (len n) (len (n+1)) (v 1 - v 0))
      let jet (n : ℕ) (x : U) (F : ℂ → Matrix I I ℂ) : Matrix (I × Fin n) (I × Fin n) ℂ :=
        Matrix.of fun i j => PowerSeries.coeff i.2
          ((PowerSeries.mk fun r => iteratedDeriv r (fun u => F u i.1 j.1) (x : ℂ) / r.factorial) *
           PowerSeries.X ^ (j.2 : ℕ))
      let eye (l : ℕ) : Matrix (Fin l) (Fin l) ℂ := 1
      let n : ℕ := len t
      let F : Matrix (K × Fin m) (J × Fin n) ℂ := (b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) *
        ((jet m (z t) (fun u => T (seg (pt u) (z t))) *
         ((1 : Matrix I I ℂ) ⊗ₖ tau t (fun i => z i)) *
         jet n (z 0) (fun u => T (seg (z 0) (pt u)))) : Matrix (I × Fin m) (I × Fin n) ℂ) *
        (a ⊗ₖ eye n)
      let short (p : Path.Homotopic.Quotient (z 0) (z t)) :=
        ∀ P : ∀ {y : U}, ℕ → Path.Homotopic.Quotient (z 0) y → Prop,
        (core (4*R) (z 0) → P 0 (.refl _)) →
        (∀ {j : ℕ} {x y : U} {q : Path.Homotopic.Quotient (z 0) x},
          P j q → edge (4*R) x y → P (j+1) (q.trans (seg x y))) → P ⌈X^20⌉₊ p
      let D := Matrix (K × Fin m) (J × Fin n) ℂ
      let W := Submodule.span ℂ {M : D | ∃ g : Matrix K J ℂ,
        (∃ p, short p ∧ g = b * T p * a) ∧ ∃ h : Matrix (Fin m) (Fin n) ℂ, M = g ⊗ₖ h}
      let rk (l : ℕ) (E : Matrix (K × Fin m) (J × Fin l) ℂ) := Matrix.rank E
      let good (M : D) := sm (C * m) M ∧ sm (-k * m)
        (M * ((1 : Matrix J J ℂ) ⊗ₖ shift n m ((z 0 : ℂ) - z t)) -
          (b * T (walk t z) * a) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))
      good F ∧ ∃ M ∈ W, good M ∧ ∃ E : D, (rk n E : ℝ) ≤ Fintype.card I * (m : ℝ) / X ∧
        sm (-X * m) (F - M - E)}
    ∃ r : ℝ, (∀ δ ∈ steps, min δ 1 ≤ r) ∧ (0 < r ↔ steps.Nonempty) ∧
      ∀ x, 0 ≤ x → (∀ δ ∈ steps, min δ 1 ≤ x) → r ≤ x := by
  intro steps
  let S := insert (0 : ℝ) ((fun δ => min δ 1) '' steps)
  have hs : S.Nonempty := ⟨0,Set.mem_insert ..⟩
  have hb : BddAbove S := by
    refine ⟨1,?_⟩
    rintro y (rfl|⟨δ,_,rfl⟩)
    · exact zero_le_one
    · exact min_le_right _ _
  have lo (δ : ℝ) (h : δ ∈ steps) : min δ 1 ≤ sSup S :=
    le_csSup hb (Set.mem_insert_of_mem _ ⟨δ,h,rfl⟩)
  have hi (x : ℝ) (hx : 0 ≤ x) (hu : ∀ δ ∈ steps, min δ 1 ≤ x) : sSup S ≤ x := by
    apply csSup_le hs
    rintro y (rfl|⟨δ,h,rfl⟩)
    · exact hx
    · exact hu δ h
  refine ⟨_,lo,⟨fun h => ?_,?_⟩,hi⟩
  · by_contra e
    exact h.not_ge (hi 0 le_rfl fun δ hd => (e ⟨δ,hd⟩).elim)
  · rintro ⟨δ,h⟩
    exact (lt_min h.1 zero_lt_one).trans_le (lo δ h)

/- 有限 étale 覆盖上的传递核。取使对偶基同时满足高度和复绝对值估计的最小指数。
   改编自 OpenAI openai/math, Curves/Taylor。 -/
set_option maxHeartbeats 3000000 in
theorem transferOrder {k : Type} [Field k] [NumberField k] (d : Polynomial k)
    (ρ : k →+* algebraicClosure ℚ ℂ) (a : k) (Z : Finset (algebraicClosure ℚ ℂ)) :
    let Q := algebraicClosure ℚ ℂ
    let R := Localization.Away d
    let t := algebraMap (Polynomial k) R Polynomial.X
    let P (A : Type) [CommRing A] [Algebra k A] {E : Type} [Field E] (ι : k →+* E) :=
      {p : A →+* E // ∀ r, p (algebraMap k A r) = ι r}
    let F (A : Type) [CommRing A] [Algebra k A] [Algebra R A] {E : Type} [Field E]
        (ι : k →+* E) (x : E) := {p : P A ι // p.1 (algebraMap R A t) = x}
    let splits (A T : Type) [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
        [Algebra R A] [Algebra R T] :=
      ∃ f : Fin (Module.finrank R A) → A →ₐ[R] T,
        ∀ (E : Type) [Field E] [IsAlgClosed E] (ι : k →+* E) (x : E)
          (p : F T ι x) (q : F A ι x), ∃! i, p.1.1.comp (f i).toRingHom = q.1.1
    let admissible : Set ℕ := {c | 1 ≤ c ∧
      ∀ (A T : Type) [CommRing A] [Algebra R A] [Algebra (Polynomial k) A] [Algebra k A]
        [IsScalarTower (Polynomial k) R A] [IsScalarTower k R A] [Module.Finite R A] [Algebra.Etale R A]
        [CommRing T] [Algebra R T] [Algebra (Polynomial k) T] [Algebra k T]
        [IsScalarTower (Polynomial k) R T] [IsScalarTower k R T] [Module.Finite R T] [Algebra.Etale R T],
      splits A T → splits T T → Module.finrank R T ≠ 0 →
      let idx := Fin (Module.finrank R A)
      let z := algebraMap R A t
      ∃ (H : ℝ), 1 ≤ H ∧ ∃ u : Bool → idx → A,
      (∀ (E : Type) [Field E] [IsAlgClosed E] (ι : k →+* E) (x : E) [Fintype (F A ι x)],
       d.eval₂ ι x ≠ 0 → ∀ b i j,
       ∑ p : F A ι x, p.1.1 (u b i) * p.1.1 (u (!b) j) = if i = j then 1 else 0) ∧
      (∀ τ : P A ρ → A →+* PowerSeries Q,
        (∀ p r, τ p (algebraMap k A r) = PowerSeries.C (ρ r)) →
        (∀ p, τ p z = PowerSeries.C (p.1 z) + PowerSeries.X) →
        (∀ p v, PowerSeries.constantCoeff (τ p v) = p.1 v) →
        ∀ m : ℕ,
        let I := (Σ x : Z, F A ρ x.val) × F A ρ (ρ a) × Bool × Fin (m+1)
        let y : Option I → Q := fun o => o.elim 1 (fun (⟨_,p⟩,q,b,i) =>
            PowerSeries.coeff i.val (∑ j, τ p.1 (u b j) * PowerSeries.C (q.1.1 (u (!b) j))))
        let L := IntermediateField.adjoin ℚ (Set.range y)
        (if h : (Set.range y).Finite ∧ NumberField L then
           letI : NumberField L := h.2
           Height.logHeight (fun i => (⟨y i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩ : L)) /
             Module.finrank ℚ L
         else 0) ≤ H + (c : ℝ) * m * Real.log (Module.finrank R A + Module.finrank R T + 2)) ∧
      ∀ (ι : k →+* ℂ) (b : Bool) (p : P A ι) (q : F A ι (ι a)) (r : ℝ), 0 ≤ r →
        ‖p.1 z‖ ≤ Real.exp r →
        (∀ y ∈ (d.map ι).roots.toFinset, Real.exp (-r) ≤ ‖p.1 z - y‖) →
        ‖∑ i, p.1 (u b i) * q.1.1 (u (!b) i)‖ ≤ Real.exp (H + (c : ℝ) * r)}
    ∃ n : WithTop ℕ, (∀ c ∈ admissible, n ≤ ↑c) ∧ (n = ⊤ ∨ ∃ c ∈ admissible, n = ↑c) := by
  intro Q R t P F splits admissible
  by_cases h : ∃ c, c ∈ admissible
  · refine ⟨↑(Nat.find h), ?_, Or.inr ⟨_, Nat.find_spec h,rfl⟩⟩
    intro c hc
    exact WithTop.coe_le_coe.mpr (Nat.find_min' h hc)
  · exact ⟨⊤,fun c hc => (h ⟨c,hc⟩).elim,Or.inl rfl⟩

def H1 : Prop :=
  (∀ R k : ℝ, 100 ≤ R → 1 ≤ k → 0 < (bestStep R k).choose) ∧
  (∀ A : Finset ℂ, let U : Set ℂ := (A : Set ℂ)ᶜ
  ∀ (S : U → Type) (T : ∀ {x y}, Path.Homotopic.Quotient x y → S x ≃ S y),
    (∀ x, T (.refl x) = .refl _) →
    (∀ {x y z} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
       T (p.trans q) = (T p).trans (T q)) →
    ∀ x s, (separationDegree A S T x s).choose ≠ ⊤)

def H2 : Prop :=
  (∀ (k : Type) [Field k] [NumberField k] (d : Polynomial k),
    d ≠ 0 → ∀ (ρ : k →+* algebraicClosure ℚ ℂ) (a : k), d.eval a ≠ 0 →
    ∀ Z : Finset (algebraicClosure ℚ ℂ), (transferOrder d ρ a Z).choose ≠ ⊤) ∧
  (let Q := algebraicClosure ℚ ℂ
  Function.Surjective ((cyclotomicCharacter Q 2).comp (MulSemiringAction.toRingAut Gal(Q/ℚ) Q)))

def H3 : Prop :=
  ((∀ R k : ℝ, 100 ≤ R → 1 ≤ k → 0 < (bestStep R k).choose) ∧
  (∀ A : Finset ℂ, let U : Set ℂ := (A : Set ℂ)ᶜ
  ∀ (S : U → Type) (T : ∀ {x y}, Path.Homotopic.Quotient x y → S x ≃ S y),
    (∀ x, T (.refl x) = .refl _) →
    (∀ {x y z} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
       T (p.trans q) = (T p).trans (T q)) →
    ∀ x s, (separationDegree A S T x s).choose ≠ ⊤)) →
  ((∀ (k : Type) [Field k] [NumberField k] (d : Polynomial k),
    d ≠ 0 → ∀ (ρ : k →+* algebraicClosure ℚ ℂ) (a : k), d.eval a ≠ 0 →
    ∀ Z : Finset (algebraicClosure ℚ ℂ), (transferOrder d ρ a Z).choose ≠ ⊤) ∧
  (let Q := algebraicClosure ℚ ℂ
  Function.Surjective ((cyclotomicCharacter Q 2).comp (MulSemiringAction.toRingAut Gal(Q/ℚ) Q)))) →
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

theorem main : H1 → H2 → H3 → OMA.R_RiemannZetaValues_irrational_eleven_R3_H3_R1.H2 := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_RiemannZetaValues_irrational_eleven_R3_H3_R1_H2_R1
