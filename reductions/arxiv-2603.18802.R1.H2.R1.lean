import OMAReductions.R_arxiv_2603_18802_R1
import Mathlib

-- Credit: @Qwert-ly
-- Upstream reduction R1 and field identities reused under Apache-2.0 (@Genovia35).

/-!
Algebraic number theory + small-splitting-prime cover reduction of
`arxiv-2603.18802.R1.H2` (`-1 <= m <= 10^7`).

1. For every integer `6 <= n <= 10^7` outside the 26 listed values, assuming
   `O(L n)` is a principal ideal domain forces a unique ramified prime divisor
   `p` of `D(n) = n^2 + 3n + 9 = c^3`, `c^3 p`, or `c^3 p^2` with `1 <= c < 46417`,
   together with explicit trace/norm/discriminant evidence at every splitting prime `q`.
2. An explicit 500-window bitmask certificate proves that every `m <= 10^7` has
   a splitting prime `q <= 269`.

This reduces `R1.H2` cleanly to four balanced finite cube-factor ranges:
- `H1`: `1 <= c < 14`;
- `H2`: `14 <= c < 1024`;
- `H3`: `1024 <= c < 20224`;
- `H4`: `20224 <= c < 46417`.
-/

namespace OMA.R_arxiv_2603_18802_R1_H2_R1

def H1 : Prop :=
  let D : ℕ → ℕ := fun m => m * m + 3 * m + 9
  let Listed : ℕ → Prop := fun m => (m : ℤ) ∈
    ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
      1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ)
  let SplitAt : ℕ → ℕ → Prop := fun m q =>
    q.Prime ∧ (D m : ZMod q) ≠ 0 ∧ ∃ x : ZMod q, x ^ 3 = m * x ^ 2 + (m + 3 : ZMod q) * x + 1
  let disc : ℤ → ℤ → ℤ → ℤ := fun t s q =>
    t * t * s * s - 4 * s ^ 3 - 4 * t ^ 3 * q - 27 * q * q + 18 * t * s * q
  let Evidence : ℕ → ℕ → ℕ → Prop := fun m p q =>
    p ≤ 4 * (m + 6) * q ∧ ∃ t s v : ℤ,
      t.natAbs ^ 3 ≤ 27 * q * (m + 6) ^ 2 ∧ s.natAbs ^ 3 ≤ 27 * q * q * (m + 6) ^ 2 ∧
      (t : ZMod p) ^ 3 = 27 * q ∧ 3 * (s : ZMod p) = (t : ZMod p) ^ 2 ∧
      0 < disc t s q ∧ disc t s q = v ^ 2
  (∀ m : ℕ, m ≤ 10000000 → ∃ q : ℕ, q ≤ 269 ∧ SplitAt m q) →
  ∀ m c : ℕ, ¬ Listed m → m ≤ 10000000 → 1 ≤ c → c < 14 →
    (D m = c ^ 3 ∨ ∃ p : ℕ, p.Prime ∧ (D m = c ^ 3 * p ∨ D m = c ^ 3 * p ^ 2) ∧
      ∀ q, SplitAt m q → Evidence m p q) → False

def H2 : Prop :=
  let D : ℕ → ℕ := fun m => m * m + 3 * m + 9
  let Listed : ℕ → Prop := fun m => (m : ℤ) ∈
    ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
      1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ)
  let SplitAt : ℕ → ℕ → Prop := fun m q =>
    q.Prime ∧ (D m : ZMod q) ≠ 0 ∧ ∃ x : ZMod q, x ^ 3 = m * x ^ 2 + (m + 3 : ZMod q) * x + 1
  let disc : ℤ → ℤ → ℤ → ℤ := fun t s q =>
    t * t * s * s - 4 * s ^ 3 - 4 * t ^ 3 * q - 27 * q * q + 18 * t * s * q
  let Evidence : ℕ → ℕ → ℕ → Prop := fun m p q =>
    p ≤ 4 * (m + 6) * q ∧ ∃ t s v : ℤ,
      t.natAbs ^ 3 ≤ 27 * q * (m + 6) ^ 2 ∧ s.natAbs ^ 3 ≤ 27 * q * q * (m + 6) ^ 2 ∧
      (t : ZMod p) ^ 3 = 27 * q ∧ 3 * (s : ZMod p) = (t : ZMod p) ^ 2 ∧
      0 < disc t s q ∧ disc t s q = v ^ 2
  (∀ m : ℕ, m ≤ 10000000 → ∃ q : ℕ, q ≤ 269 ∧ SplitAt m q) →
  ∀ m c : ℕ, ¬ Listed m → m ≤ 10000000 → 14 ≤ c → c < 1024 →
    (D m = c ^ 3 ∨ ∃ p : ℕ, p.Prime ∧ (D m = c ^ 3 * p ∨ D m = c ^ 3 * p ^ 2) ∧
      ∀ q, SplitAt m q → Evidence m p q) → False

def H3 : Prop :=
  let D : ℕ → ℕ := fun m => m * m + 3 * m + 9
  let Listed : ℕ → Prop := fun m => (m : ℤ) ∈
    ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
      1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ)
  let SplitAt : ℕ → ℕ → Prop := fun m q =>
    q.Prime ∧ (D m : ZMod q) ≠ 0 ∧ ∃ x : ZMod q, x ^ 3 = m * x ^ 2 + (m + 3 : ZMod q) * x + 1
  let disc : ℤ → ℤ → ℤ → ℤ := fun t s q =>
    t * t * s * s - 4 * s ^ 3 - 4 * t ^ 3 * q - 27 * q * q + 18 * t * s * q
  let Evidence : ℕ → ℕ → ℕ → Prop := fun m p q =>
    p ≤ 4 * (m + 6) * q ∧ ∃ t s v : ℤ,
      t.natAbs ^ 3 ≤ 27 * q * (m + 6) ^ 2 ∧ s.natAbs ^ 3 ≤ 27 * q * q * (m + 6) ^ 2 ∧
      (t : ZMod p) ^ 3 = 27 * q ∧ 3 * (s : ZMod p) = (t : ZMod p) ^ 2 ∧
      0 < disc t s q ∧ disc t s q = v ^ 2
  (∀ m : ℕ, m ≤ 10000000 → ∃ q : ℕ, q ≤ 269 ∧ SplitAt m q) →
  ∀ m c : ℕ, ¬ Listed m → m ≤ 10000000 → 1024 ≤ c → c < 20224 →
    (D m = c ^ 3 ∨ ∃ p : ℕ, p.Prime ∧ (D m = c ^ 3 * p ∨ D m = c ^ 3 * p ^ 2) ∧
      ∀ q, SplitAt m q → Evidence m p q) → False

def H4 : Prop :=
  let D : ℕ → ℕ := fun m => m * m + 3 * m + 9
  let Listed : ℕ → Prop := fun m => (m : ℤ) ∈
    ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
      1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ)
  let SplitAt : ℕ → ℕ → Prop := fun m q =>
    q.Prime ∧ (D m : ZMod q) ≠ 0 ∧ ∃ x : ZMod q, x ^ 3 = m * x ^ 2 + (m + 3 : ZMod q) * x + 1
  let disc : ℤ → ℤ → ℤ → ℤ := fun t s q =>
    t * t * s * s - 4 * s ^ 3 - 4 * t ^ 3 * q - 27 * q * q + 18 * t * s * q
  let Evidence : ℕ → ℕ → ℕ → Prop := fun m p q =>
    p ≤ 4 * (m + 6) * q ∧ ∃ t s v : ℤ,
      t.natAbs ^ 3 ≤ 27 * q * (m + 6) ^ 2 ∧ s.natAbs ^ 3 ≤ 27 * q * q * (m + 6) ^ 2 ∧
      (t : ZMod p) ^ 3 = 27 * q ∧ 3 * (s : ZMod p) = (t : ZMod p) ^ 2 ∧
      0 < disc t s q ∧ disc t s q = v ^ 2
  (∀ m : ℕ, m ≤ 10000000 → ∃ q : ℕ, q ≤ 269 ∧ SplitAt m q) →
  ∀ m c : ℕ, ¬ Listed m → m ≤ 10000000 → 20224 ≤ c → c < 46417 →
    (D m = c ^ 3 ∨ ∃ p : ℕ, p.Prime ∧ (D m = c ^ 3 * p ∨ D m = c ^ 3 * p ^ 2) ∧
      ∀ q, SplitAt m q → Evidence m p q) → False

section Helpers

noncomputable section
open Classical
open OMA.S_arxiv_2603_18802 Polynomial NumberField Module
open scoped NumberField nonZeroDivisors

private def D (m : ℕ) := m*m + 3*m + 9

private def Listed (m : ℕ) : Prop := (m : ℤ) ∈
  ({-1, 0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 39, 54, 66, 93, 286, 397, 911,
    1259, 1283, 1598, 2389, 7837, 12745, 263135, 506370} : Finset ℤ)

private def SplitAt (m q : ℕ) : Prop := q.Prime ∧ (D m : ZMod q) ≠ 0 ∧
  ∃ x : ZMod q, x^3 = m*x^2 + (m+3 : ZMod q)*x + 1

private def disc (t s q : ℤ) := t*t*s*s - 4*s^3 - 4*t^3*q - 27*q*q + 18*t*s*q

private def Evidence (m p q : ℕ) : Prop :=
  p ≤ 4*(m+6)*q ∧ ∃ t s v : ℤ,
    t.natAbs^3 ≤ 27*q*(m+6)^2 ∧ s.natAbs^3 ≤ 27*q*q*(m+6)^2 ∧
    (t : ZMod p)^3 = 27*q ∧ 3*(s : ZMod p) = (t : ZMod p)^2 ∧
    0 < disc t s q ∧ disc t s q = v^2

private def Bad (m : ℕ) : Prop := ¬ Listed m ∧ m ≤ 10000000 ∧
  ∃ c : ℕ, 0 < c ∧ (D m = c^3 ∨ ∃ p : ℕ, p.Prime ∧
    (D m = c^3*p ∨ D m = c^3*p^2) ∧ ∀ q, SplitAt m q → Evidence m p q)

private noncomputable def cub {R : Type*} [CommRing R] (m : R) : R[X] :=
  (⟨1, -m, -(m+3), -1⟩ : Cubic R).toPoly

private theorem cub_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : R) :
    (cub m).map φ = cub (φ m) := by simp [cub, Cubic.toPoly, map_ofNat]

private theorem eq_cub (m : ℤ) : shanksPoly m = cub (m : ℚ) := by
  simp [cub, Cubic.toPoly, shanksPoly, sub_eq_add_neg]
  ring

private theorem irr (m : ℤ) : Irreducible (shanksPoly m) := by
  have hm : (cub m).Monic := Cubic.monic_of_a_eq_one' ..
  rw [eq_cub, ← show (cub m).map (algebraMap ℤ ℚ) = cub (m : ℚ) from cub_map _ _]
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ hm
  rw [cub_map]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (cub ((Int.castRingHom (ZMod 2)) m)).natDegree = 3 from
        Cubic.natDegree_of_a_ne_zero' one_ne_zero]
    decide
  · generalize (Int.castRingHom (ZMod 2)) m = t
    intro x
    simp only [Polynomial.IsRoot, cub, Cubic.toPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    revert x t
    decide

private theorem mapped (parameter : ℤ) (field : Type*) [Field field] [Algebra ℚ field] :
    (shanksPoly parameter).map (algebraMap ℚ field) =
      X ^ 3 - C (parameter : field) * X ^ 2 - C ((parameter : field) + 3) * X - 1 := by
  simp [shanksPoly]

private theorem has_root (parameter : ℤ) : ∃ root : L parameter,
    root ^ 3 - (parameter : L parameter) * root ^ 2 - ((parameter : L parameter) + 3) * root - 1 = 0 := by
  have degreeThree : (shanksPoly parameter).natDegree = 3 := by
    have form : shanksPoly parameter = (⟨1, -(parameter : ℚ), -((parameter : ℚ) + 3), -1⟩ : Cubic ℚ).toPoly := by
      simp [Cubic.toPoly, shanksPoly, sub_eq_add_neg]; ring
    rw [form]
    exact Cubic.natDegree_of_a_ne_zero' (one_ne_zero : (1 : ℚ) ≠ 0)
  have nonconstant : ((shanksPoly parameter).map (algebraMap ℚ (L parameter))).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ (L parameter)).injective, degreeThree]
    decide
  obtain ⟨root, found⟩ := (SplittingField.splits (shanksPoly parameter)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne nonconstant)
  rw [mapped] at found
  exact ⟨root, by simpa only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] using found⟩

private theorem splits_from_root {field : Type*} [Field field] [Algebra ℚ field]
    (parameter : ℤ) (root : field)
    (relation : root ^ 3 - (parameter : field) * root ^ 2 - ((parameter : field) + 3) * root - 1 = 0) :
    ((shanksPoly parameter).map (algebraMap ℚ field)).Splits := by
  let next := -root ^ 2 + (parameter : field) * root + (parameter : field) + 2
  let last := root ^ 2 - ((parameter : field) + 1) * root - 2
  have trace : root + next + last = (parameter : field) := by dsimp [next, last]; ring
  have pairs : root * next + root * last + next * last = -((parameter : field) + 3) := by
    dsimp [next, last]; linear_combination ((parameter : field) + 1 - root) * relation
  have prod : root * next * last = 1 := by
    dsimp [next, last]; linear_combination (root * ((parameter : field) + 1 - root) + 1) * relation
  have factors : (shanksPoly parameter).map (algebraMap ℚ field) =
      (X - C root) * (X - C next) * (X - C last) := by
    calc
      _ = X ^ 3 - C (root + next + last) * X ^ 2 +
          C (root * next + root * last + next * last) * X - C (root * next * last) := by
            rw [trace, pairs, prod, mapped]; simp [sub_eq_add_neg]; ring
      _ = _ := by simp only [map_add, map_mul]; ring
  rw [factors]
  exact ((Splits.X_sub_C root).mul (Splits.X_sub_C next)).mul (Splits.X_sub_C last)

variable {K : Type} [Field K] [NumberField K]

private structure Model (K : Type) [Field K] [NumberField K] (m : ℕ) where
  rk : finrank ℚ K = 3
  s : 𝓞 K ≃+* 𝓞 K
  cyc : ∀ a, s (s (s a)) = a
  fix : ∀ a, s a = a → ∃ t : ℤ, a = t
  norm : ∀ a, a * s a * s (s a) = (Algebra.norm ℤ a : 𝓞 K)
  j : 𝓞 K →+* ℝ
  inj : Function.Injective j
  x : 𝓞 K
  lo : (m : ℝ)+1 < j x
  hi : j x < (m : ℝ)+2
  pair : x * s x = -x-1
  sum : x + s x + s (s x) = m

private theorem largeRoot (m : ℤ) (h : 6 ≤ m) : ∃ a : ℝ, (m : ℝ)+1 < a ∧ a < (m : ℝ)+2 ∧
    a^3 - m*a^2 - ((m : ℝ)+3)*a - 1 = 0 := by
  let f := fun a : ℝ => a^3 - m*a^2 - ((m : ℝ)+3)*a - 1
  have mh : (6:ℝ) ≤ m := by exact_mod_cast h
  have a : f (m+1) < 0 := by dsimp [f]; nlinarith
  have b : 0 < f (m+2) := by dsimp [f]; nlinarith
  obtain ⟨z,⟨hz,hw⟩,e⟩ := intermediate_value_Icc (show (m:ℝ)+1 ≤ m+2 by linarith)
    (show ContinuousOn f _ from (show Continuous f by unfold f; fun_prop).continuousOn)
    (show (0:ℝ) ∈ Set.Icc (f (m+1)) (f (m+2)) from ⟨a.le,b.le⟩)
  exact ⟨z,hz.lt_of_ne (by intro he; rw [he,e] at a; exact lt_irrefl _ a),
    hw.lt_of_ne (by intro he; rw [← he,e] at b; exact lt_irrefl _ b),e⟩

private theorem makeModel (n : ℕ) (hn : 6 ≤ n) : Nonempty (Model (L n) n) := by
  let m : ℤ := n

  let f := shanksPoly m
  have hi : Fact (Irreducible f) := ⟨irr m⟩
  have : (shanksPoly m).IsSplittingField ℚ (L m) :=
    Polynomial.IsSplittingField.splittingField _
  have : IsGalois ℚ (L m) := IsGalois.of_separable_splitting_field (irr m).separable
  have hd : f.natDegree = 3 := by
    change (shanksPoly m).natDegree = 3
    rw [eq_cub]
    exact Cubic.natDegree_of_a_ne_zero' one_ne_zero
  obtain ⟨x, hx⟩ := has_root m
  have hx' : aeval x f = 0 := by simpa [f, shanksPoly] using hx
  let φ := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) x (by simpa [aeval_def] using hx')
  let r := AdjoinRoot.root f
  have hr : aeval r f = 0 := (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  have hr' : r ^ 3 - (m : AdjoinRoot f) * r ^ 2 - ((m : AdjoinRoot f) + 3) * r - 1 = 0 := by
    change aeval r (shanksPoly m) = 0 at hr
    simp only [shanksPoly, map_sub, map_mul, map_pow, aeval_X, map_one, map_add, map_intCast, map_ofNat] at hr
    exact hr
  let ψ := SplittingField.lift f (splits_from_root m r hr')
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (f := (φ.comp ψ).toLinearMap)
      (φ.comp ψ).injective y
    exact ⟨ψ z, hz⟩
  let e := AlgEquiv.ofBijective φ ⟨φ.injective, surj⟩
  let pb := AdjoinRoot.powerBasis (irr m).ne_zero

  have rk : finrank ℚ (L m) = 3 := by
    rw [← e.toLinearEquiv.finrank_eq,finrank_eq_card_basis pb.basis,Fintype.card_fin]
    exact hd
  have er : e r = x := by
    change φ r = x
    dsimp only [φ, r]
    exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ (L m)) x _
  have re : e.symm x = r := by rw [← er,e.symm_apply_apply]
  obtain ⟨a,ha,hb,he⟩ := largeRoot m (by dsimp [m]; omega)
  have aa : aeval a f = 0 := by simpa [f,shanksPoly] using he
  let j0 := (AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℝ) a
    (by simpa [aeval_def] using aa)).comp e.symm.toAlgHom
  have jx : j0 x = a := by
    dsimp only [j0, AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
    rw [re]; exact AdjoinRoot.liftAlgHom_root ..
  let y := -x^2 + (m : L m)*x + m + 2
  have xy : x*y = -x-1 := by unfold y; linear_combination -hx
  have xn : x ≠ 0 := by intro h; simp [h] at hx
  have yy : aeval y f = 0 := by
    simp only [f,shanksPoly,map_sub,map_pow,aeval_X,map_mul,map_add,map_one,
      map_intCast,map_ofNat]
    apply mul_left_cancel₀ (pow_ne_zero 3 xn)
    rw [mul_zero]
    calc
      _ = (x*y)^3 - m*x*(x*y)^2 - (m+3 : L m)*x^2*(x*y) - x^3 := by ring
      _ = 0 := by rw [xy]; linear_combination hx
  let t := (AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ (L m)) y
    (by simpa [aeval_def] using yy)).comp e.symm.toAlgHom
  let σ := AlgEquiv.ofBijective t ⟨t.injective,LinearMap.surjective_of_injective
    (f := t.toLinearMap) t.injective⟩
  have sx : σ x = y := by
    change t x = _
    dsimp only [t,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom]
    rw [re]; exact AdjoinRoot.liftAlgHom_root ..
  have sy : y*σ y = -y-1 := by simpa [sx] using congrArg σ xy
  have yn : y ≠ 0 := by intro h; simp [h] at sy
  have sm : x+y+σ y = m := by
    apply mul_left_cancel₀ yn
    have hy : y = -x^2 + (m : L m)*x + m + 2 := rfl
    have xx : y*(x+y-(m : L m)) - y - 1 = 0 := by
      calc
        _ = y*x - x*(x*y) + m*(x*y) + y - 1 := by linear_combination y*hy
        _ = 0 := by rw [mul_comm y x,xy]; linear_combination hy
    linear_combination xx + sy
  have ns : σ ≠ 1 := by
    intro h
    have hh := congrArg j0 (show x*x = -x-1 by
      rw [h,AlgEquiv.one_apply] at sx
      rwa [← sx] at xy)
    simp only [map_mul,map_sub,map_neg,map_one,jx] at hh
    nlinarith [show (6:ℝ) ≤ m by exact_mod_cast (show (6:ℤ) ≤ m by dsimp [m]; omega)]
  have card : Nat.card (L m ≃ₐ[ℚ] L m) = 3 := (IsGalois.card_aut_eq_finrank ℚ _).trans rk
  have pow : σ^3 = 1 := by rw [← card]; exact pow_card_eq_one'
  have cyc (v : L m) : σ (σ (σ v)) = v := by
    have l := congrArg (fun g : L m ≃ₐ[ℚ] L m => g v) pow
    rw [pow_succ σ 2,sq] at l
    exact l
  have n2 : σ^2 ≠ 1 := by
    intro h; rw [pow_succ σ 2,h,one_mul] at pow; exact ns pow
  have n3 : σ ≠ σ^2 := fun h => ns (by
    rw [sq] at h; exact (mul_left_cancel (show σ*σ = σ*1 by rw [mul_one]; exact h.symm)))
  have all : (Finset.univ : Finset (L m ≃ₐ[ℚ] L m)) = {1,σ,σ^2} := by
    symm; apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card,card]
    rw [Finset.card_insert_of_notMem (by simp [ns.symm,n2.symm]),
        Finset.card_insert_of_notMem (by simp [n3]),Finset.card_singleton]
  let s := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let j := j0.toRingHom.comp (algebraMap (𝓞 (L m)) (L m))
  have xi : IsIntegral ℤ x := by
    refine ⟨cub m,Cubic.monic_of_a_eq_one' ..,?_⟩
    have hmap : (cub m).map (algebraMap ℤ (L m)) =
        X^3 - C (m : L m)*X^2 - C ((m : L m)+3)*X - 1 := by
      simp [cub,Cubic.toPoly,sub_eq_add_neg,C_ofNat]
      ring
    have heval : Polynomial.eval₂ (algebraMap ℤ (L m)) x (cub m) =
        Polynomial.eval₂ (RingHom.id (L m)) x ((cub m).map (algebraMap ℤ (L m))) := by
      rw [Polynomial.eval₂_map, RingHom.id_comp]
    rw [heval, hmap]
    simpa [Polynomial.eval₂_id, sub_eq_add_neg] using hx
  let X0 : 𝓞 (L m) := ⟨x,xi⟩
  refine ⟨⟨rk,s,fun v => NumberField.RingOfIntegers.ext (cyc v),?_,?_,j,
    j0.injective.comp NumberField.RingOfIntegers.coe_injective,X0,?_,?_,?_,?_⟩⟩
  · intro v h
    have sv : σ (v : L m) = v := congrArg (algebraMap (𝓞 (L m)) (L m)) h
    have mem := (IsGalois.mem_bot_iff_fixed (F := ℚ) (v : L m)).mpr (by
      intro g
      have hg := Finset.mem_univ g
      rw [all] at hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl|rfl
      · rfl
      · exact sv
      · rw [sq]; change σ (σ (v : L m)) = _; rw [sv,sv])
    obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp mem
    have hu' : ((v : L m)) = algebraMap ℚ (L m) u := hu.symm
    have hu'' : ((v : L m)) = (u : L m) := hu'
    obtain ⟨b,eb⟩ := v.2.exists_int_iff_exists_rat.mp ⟨u,hu''⟩
    have eb' : ((v : L m)) = (b : L m) := eb
    exact ⟨b,NumberField.RingOfIntegers.ext eb'⟩
  · intro v
    have en := Algebra.norm_eq_prod_automorphisms ℚ (v : L m)
    rw [← Algebra.coe_norm_int,all] at en
    apply NumberField.RingOfIntegers.ext
    rw [Finset.prod_insert (show (1 : L m ≃ₐ[ℚ] L m) ∉ ({σ,σ^2} : Finset _) by
      simp [ns.symm,n2.symm]),Finset.prod_insert (show σ ∉ ({σ^2} : Finset _) by simp [n3]),
      Finset.prod_singleton] at en
    change (v : L m) * σ v * σ (σ v) = algebraMap (𝓞 (L m)) (L m) _
    rw [map_intCast,mul_assoc]
    rw [map_intCast] at en
    rw [sq] at en
    exact en.symm
  · change (n:ℝ)+1 < j0 x; rw [jx]; simpa [m] using ha
  · change j0 x < (n:ℝ)+2; rw [jx]; simpa [m] using hb
  · apply NumberField.RingOfIntegers.ext
    change x * σ x = algebraMap (𝓞 (L m)) (L m) (-X0-1)
    rw [sx,map_sub,map_neg,map_one]
    exact xy
  · apply NumberField.RingOfIntegers.ext
    change x + σ x + σ (σ x) = algebraMap (𝓞 (L m)) (L m) (n : 𝓞 (L m))
    rw [sx,map_natCast]; simpa [m] using sm

namespace Model
variable {m : ℕ} (M : Model K m)
private abbrev N (a : 𝓞 K) := (Algebra.norm ℤ a).natAbs

private theorem nunit (a : 𝓞 K) : N a = 1 ↔ IsUnit a := by
  rw [N,← Ideal.absNorm_span_singleton,Ideal.absNorm_eq_one_iff,Ideal.span_singleton_eq_top]

include M in
private theorem constN (n : ℕ) : N (n : 𝓞 K) = n^3 := by
  rw [N,Algebra.norm_natCast,RingOfIntegers.rank,M.rk,Int.natAbs_pow,Int.natAbs_natCast]

omit [NumberField K] in
private theorem nmap {a b : 𝓞 K} (h : a ∣ b) : N a ∣ N b := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨N u,by simp [N,Int.natAbs_mul]⟩

private theorem xyz : M.x * M.s M.x * M.s (M.s M.x) = 1 := by
  have b := congrArg M.s M.pair
  have c := congrArg M.s b
  simp only [map_sub,map_mul,map_neg,map_one,M.cyc] at b c
  linear_combination M.s (M.s M.x)*M.pair - c

private theorem dif : (M.x-M.s M.x)*(M.s M.x-M.s (M.s M.x))*(M.s (M.s M.x)-M.x) =
    (D m : 𝓞 K) := by
  have b := congrArg M.s M.pair
  have c := congrArg M.s b
  simp only [map_sub,map_mul,map_neg,map_one,M.cyc] at b c
  simp only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,← M.sum]
  linear_combination (M.s M.x-M.x-3)*M.pair +
    (M.s (M.s M.x)-M.s M.x-3)*b + (M.x-M.s (M.s M.x)-3)*c

private theorem cubeAssoc : Associated ((M.x-M.s M.x)^3) (D m : 𝓞 K) := by
  let a := M.x-M.s M.x
  have h : M.s a*(M.x*M.s M.x) = a := by
    have b := congrArg M.s M.pair
    simp only [map_sub,map_mul,map_neg,map_one] at b
    simp only [a,map_sub]
    linear_combination M.s M.x*M.pair - M.x*b
  have u : IsUnit (M.x*M.s M.x) := isUnit_of_dvd_one ⟨_, M.xyz.symm⟩
  have l := associated_mul_unit_left (M.s a) _ u
  rw [h] at l
  have t : Associated (M.s a) (M.s (M.s a)) := l.map M.s
  rw [← M.dif]
  change Associated (a^3) _
  have e := ((Associated.refl a).mul_mul l).mul_mul (l.trans t)
  rw [pow_succ a 2,sq]
  simpa only [a,map_sub,M.cyc] using e

include M in
private theorem nonunit {p : ℕ} (hp : p.Prime) : ¬IsUnit (p : 𝓞 K) := by
  rw [← nunit,M.constN]
  exact (one_lt_pow₀ hp.one_lt (by decide : (3:ℕ) ≠ 0)).ne'

include M in
private theorem positive {a : 𝓞 K} {p : ℕ} (h : N a = p) :
    ∃ b : 𝓞 K, Associated a b ∧ Algebra.norm ℤ b = (p : ℤ) := by
  unfold N at h
  by_cases e : Algebra.norm ℤ a = (p:ℤ)
  · exact ⟨a,.refl _,e⟩
  refine ⟨-a,⟨-1,by simp⟩,?_⟩
  have hn : Algebra.norm ℤ (-a) = -Algebra.norm ℤ a := by
    apply Int.cast_injective (α := 𝓞 K)
    rw [Int.cast_neg,← M.norm,← M.norm]
    simp
  omega

include M in
private theorem split_norm [IsPrincipalIdealRing (𝓞 K)] {q : ℕ} (hq : SplitAt m q) :
    ∃ a : 𝓞 K, Algebra.norm ℤ a = (q:ℤ) := by
  obtain ⟨hp,hd,t,ht⟩ := hq
  have : Fact q.Prime := ⟨hp⟩
  have nq : ¬ Prime (q : 𝓞 K) := by
    intro h
    let k := t.val
    have dv : (q : ℤ) ∣ (k:ℤ)^3-(m:ℤ)*(k:ℤ)^2-((m:ℤ)+3)*k-1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [k,ZMod.natCast_zmod_val]
      linear_combination ht
    let a := (k : 𝓞 K) - M.x
    have prod : (q : 𝓞 K) ∣ a*M.s a*M.s (M.s a) := by
      have e := map_dvd (algebraMap ℤ (𝓞 K)) dv
      simp only [map_sub,map_pow,map_mul,map_add,map_one,map_natCast,map_ofNat] at e
      convert e using 1
      have b := congrArg M.s M.pair
      have c := congrArg M.s b
      simp only [map_sub,map_mul,map_neg,map_one,M.cyc] at b c
      simp only [a,map_sub,map_natCast]
      linear_combination (-(k:𝓞 K) - (k:𝓞 K)^2)*M.sum + (k:𝓞 K)*(M.pair+b+c) - M.xyz
    have rot {b : 𝓞 K} (h : (q : 𝓞 K) ∣ b) : (q : 𝓞 K) ∣ M.s b := by
      simpa using map_dvd M.s h
    have first : (q : 𝓞 K) ∣ a := by
      rcases h.dvd_or_dvd prod with u|u
      · rcases h.dvd_or_dvd u with v|v
        · exact v
        · simpa only [M.cyc] using rot (rot v)
      · simpa only [M.cyc] using rot u
    have da : (q : 𝓞 K) ∣ M.x-M.s M.x := by
      convert dvd_sub (rot first) first using 1
      simp [a]
    have dd : (q : 𝓞 K) ∣ (D m : 𝓞 K) := by
      rw [← M.dif]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left da _) _
    have e := nmap dd
    rw [M.constN,M.constN] at e
    exact hd ((ZMod.natCast_eq_zero_iff ..).mpr (hp.dvd_of_dvd_pow
      ((dvd_pow_self q (by decide : 3 ≠ 0)).trans e)))
  obtain ⟨a,ha,b,eb⟩ := WfDvdMonoid.exists_irreducible_factor (M.nonunit hp)
    (Nat.cast_ne_zero.mpr hp.ne_zero)
  have nb : ¬ IsUnit b := by
    intro h
    apply nq
    rw [eb]
    exact (associated_mul_unit_right a b h).prime ha.prime
  have e : q^3 = N a*N b := by rw [← M.constN,eb]; simp [N,Int.natAbs_mul]
  obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow hp).mp (show N a ∣ q^3 from ⟨_,e⟩)
  have alt : N a = q ∨ N b = q := by
    have ua := mt (nunit a).mp ha.not_isUnit
    have ub := mt (nunit b).mp nb
    interval_cases i
    · simp [h] at ua
    · exact .inl (by simpa using h)
    · right
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      rw [← h,← e,h]; ring
    · rw [h] at e
      exact (ub (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
        (by simpa using e.symm))).elim
  rcases alt with l|l
  · obtain ⟨v,_,hv⟩ := M.positive l; exact ⟨v,hv⟩
  · obtain ⟨v,_,hv⟩ := M.positive l; exact ⟨v,hv⟩

private structure Ram (M : Model K m) (p : ℕ) where
  a : 𝓞 K
  pn : p.Prime
  hn : Algebra.norm ℤ a = (p:ℤ)
  u : (𝓞 K)ˣ
  hu : (p : 𝓞 K) * u.val = a^3
  w : (𝓞 K)ˣ
  hw : a * w.val = M.s a

include M in
private theorem ram [IsPrincipalIdealRing (𝓞 K)] {p : ℕ} (hp : p.Prime)
    (h : ¬ 3 ∣ (D m).factorization p) : Nonempty (Ram M p) := by
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a,irr,ha⟩ := WfDvdMonoid.exists_irreducible_factor (M.nonunit hp) hp0
  have pr := irr.prime
  have dp : p ∣ N a := by
    have e := nmap ha
    rw [M.constN] at e
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp e
    rw [hi]
    exact dvd_pow_self _ (by intro hi0; apply irr.not_isUnit; rw [← nunit,hi,hi0,pow_zero])
  have hd : D m ≠ 0 := by unfold D; positivity
  let b := ordCompl[p] (D m)
  have eq : (p : 𝓞 K)^((D m).factorization p) * (b : 𝓞 K) = D m := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self (D m) p
  have nb : ¬a ∣ (b : 𝓞 K) := by
    intro e
    have ee := dp.trans (nmap e)
    rw [M.constN] at ee
    exact Nat.not_dvd_ordCompl hp hd (hp.dvd_of_dvd_pow ee)
  have nz : (D m : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have ad : M.x-M.s M.x ≠ 0 := by
    intro z
    rw [← M.dif,z,zero_mul,zero_mul] at nz
    contradiction
  have v := multiplicity_eq_of_associated_right (a := a) M.cubeAssoc
  have nz1 : (p : 𝓞 K)^((D m).factorization p)*(b : 𝓞 K) ≠ 0 := by rw [eq]; exact nz
  have v1 := multiplicity_mul pr (FiniteMultiplicity.of_prime_left pr nz1)
  rw [eq, (FiniteMultiplicity.of_prime_left pr hp0).multiplicity_pow pr,
    multiplicity_eq_zero.mpr nb,add_zero] at v1
  rw [(FiniteMultiplicity.of_prime_left pr ad).multiplicity_pow pr,v1] at v
  have k := (Nat.prime_three.dvd_mul.mp (show 3 ∣ (D m).factorization p *
    multiplicity a (p : 𝓞 K) from ⟨_,v.symm⟩)).resolve_left h
  have d3 : a^3 ∣ (p : 𝓞 K) :=
    (pow_dvd_pow a (Nat.le_of_dvd (multiplicity_pos_of_dvd ha) k)).trans
      (pow_multiplicity_dvd ..)
  obtain ⟨c,hc⟩ := d3
  have normeq : p^3 = N a^3 * N c := by
    rw [← M.constN,hc]; simp [N,Int.natAbs_mul,Int.natAbs_pow]
  have na : N a = p := by
    have aa : N a ^ 3 ≤ p^3 := Nat.le_of_dvd (pow_pos hp.pos 3) ⟨_,normeq⟩
    have := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp aa
    have pos : 0 < N a := by
      by_contra! g
      rw [Nat.eq_zero_of_le_zero g] at normeq
      exact (pow_ne_zero 3 hp.ne_zero) (by simpa using normeq)
    exact le_antisymm this (Nat.le_of_dvd pos dp)
  have uc : IsUnit c := by
    rw [← nunit]
    rw [na] at normeq
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (by simpa using normeq.symm)
  obtain ⟨r,ar,nr⟩ := M.positive na
  have pa : Associated (p : 𝓞 K) (r^3) := by
    rw [hc]; exact (associated_mul_unit_left _ _ uc).trans ar.pow_pow
  have rp := ar.prime pr
  have sr : Prime (M.s r) := by
    exact (MulEquiv.prime_iff M.s).mpr rp
  have pp : Associated (p : 𝓞 K) ((M.s r)^3) := by
    simpa using pa.map M.s
  obtain ⟨w,hw⟩ := Associated.of_pow_associated_of_prime rp sr (by decide : 0<3)
    (pa.symm.trans pp)
  obtain ⟨u,hu⟩ := pa
  exact ⟨⟨r,hp,nr,u,hu,w,hw⟩⟩

private abbrev Cubes (K : Type) [Field K] [NumberField K] :=
  (powMonoidHom (α := (𝓞 K)ˣ) 3).range
private instance cubesCommGroup (K : Type) [Field K] [NumberField K] :
    CommGroup ((𝓞 K)ˣ ⧸ Cubes K) :=
  QuotientGroup.Quotient.commGroup (Cubes K)
private abbrev cls (K : Type) [Field K] [NumberField K] := QuotientGroup.mk' (Cubes K)

private theorem kill (x : (𝓞 K)ˣ) : cls K x ^ 3 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩

private theorem cubeEq {a : (𝓞 K)ˣ} (h : cls K a = 1) : ∃ b : (𝓞 K)ˣ, b^3=a :=
  (QuotientGroup.eq_one_iff _).mp h

private def twist : (𝓞 K)ˣ →* (𝓞 K)ˣ := Units.map M.s.toRingHom.toMonoidHom

variable {M} {p q : ℕ}

private theorem Ram.twistU (P : Ram M p) : cls K (M.twist P.u) = cls K P.u := by
  have eq : M.twist P.u = P.u * P.w^3 := by
    apply Units.ext
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr P.pn.ne_zero : (p : 𝓞 K) ≠ 0)
    change (p:𝓞 K)*M.s P.u.val = p*(P.u.val*P.w.val^3)
    rw [← mul_assoc,P.hu,← mul_pow,P.hw]
    simpa using congrArg M.s P.hu
  calc cls K (M.twist P.u)
      = cls K (P.u * P.w^3) := by rw [eq]
    _ = cls K P.u * cls K (P.w^3) := by rw [map_mul]
    _ = cls K P.u * (cls K P.w)^3 := by rw [map_pow]
    _ = cls K P.u * 1 := by rw [kill]
    _ = cls K P.u := by rw [mul_one]

private theorem Ram.twistW (P : Ram M p) :
    cls K P.w = cls K (M.twist P.w) * cls K P.u := by
  have e : M.twist P.w * P.u * P.w^2 = 1 := by
    apply Units.ext
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr P.pn.ne_zero : (p : 𝓞 K) ≠ 0)
    change (p:𝓞 K)*(M.s P.w.val * P.u.val * P.w.val^2) = p*1
    calc
      _ = P.a * (P.a*P.w.val) * ((P.a*P.w.val)*M.s P.w.val) := by
        rw [show (p:𝓞 K)*(M.s P.w.val * P.u.val * P.w.val^2) =
          (p*P.u.val)*M.s P.w.val*P.w.val^2 by ring,P.hu]; ring
      _ = _ := by rw [P.hw,← map_mul,P.hw,M.norm,P.hn,Int.cast_natCast,mul_one]
  apply mul_right_cancel (b := cls K P.w ^ 2)
  have h := congrArg (cls K) e
  simp only [map_mul,map_pow,map_one] at h
  rw [h,← pow_succ' _ 2,kill]

private theorem ram_indep (P : Ram M p) (Q : Ram M q) (pq : p ≠ q)
    {i j : ℕ} (h : cls K P.u^i * cls K Q.u^j = 1) : 3 ∣ i ∧ 3 ∣ j := by
  rw [← map_pow,← map_pow,← map_mul] at h
  obtain ⟨b,hb⟩ := cubeEq h
  let r : 𝓞 K := P.a^i * Q.a^j * (↑(b⁻¹) : 𝓞 K)
  have r3 : r^3 = (p : 𝓞 K)^i*q^j := by
    have z : b.val^3 = P.u.val^i * Q.u.val^j := congrArg Units.val hb
    dsimp [r]
    calc
      _ = (P.a^3)^i * (Q.a^3)^j * (↑(b⁻¹) : 𝓞 K)^3 := by ring
      _ = (p:𝓞 K)^i*q^j * (P.u.val^i * Q.u.val^j) * (↑(b⁻¹) : 𝓞 K)^3 := by
        rw [← P.hu,← Q.hu,mul_pow,mul_pow];ring
      _ = _ := by rw [← z,mul_assoc,← mul_pow,Units.mul_inv,one_pow,mul_one]
  have fix : M.s r = r := by
    apply M.inj
    apply (show Odd 3 by decide).pow_injective
    change (M.j (M.s r))^3 = (M.j r)^3
    have hfix3 : (M.s r)^3 = r^3 := by
      rw [← map_pow M.s, r3]
      simp
    calc (M.j (M.s r))^3 = M.j ((M.s r)^3) := by rw [map_pow]
      _ = M.j (r^3) := by rw [hfix3]
      _ = (M.j r)^3 := by rw [map_pow]
  obtain ⟨t,et⟩ := M.fix _ fix
  rw [et] at r3
  have eq : t^3 = (p : ℤ)^i*q^j := by
    apply Int.cast_injective (α := 𝓞 K); push_cast; exact r3
  have nat : t.natAbs^3 = p^i*q^j := by
    have h := congrArg Int.natAbs eq
    simpa [Int.natAbs_mul,Int.natAbs_pow] using h
  have a := congrArg Nat.factorization nat
  rw [Nat.factorization_mul (pow_ne_zero _ P.pn.ne_zero) (pow_ne_zero _ Q.pn.ne_zero),
    P.pn.factorization_pow,Q.pn.factorization_pow,Nat.factorization_pow] at a
  constructor
  · exact ⟨t.natAbs.factorization p,by simpa [Finsupp.single_apply,pq,pq.symm] using
      (DFunLike.congr_fun a p).symm⟩
  · exact ⟨t.natAbs.factorization q,by simpa [Finsupp.single_apply,pq,pq.symm] using
      (DFunLike.congr_fun a q).symm⟩

private abbrev Index := Fin 3 × Fin 3 × Fin 3

private def ramWord (P : Ram M p) (Q : Ram M q) (a : Index) :=
  P.u ^ a.1.val * Q.u ^ a.2.1.val * P.w ^ a.2.2.val

-- Applying the automorphism to a relation recovers the third exponent.
private theorem ramInj (P : Ram M p) (Q : Ram M q) (pq : p ≠ q) :
    Function.Injective (fun a => cls K (ramWord P Q a)) := by
  intro a b h
  have sep {i j k l : Fin 3} (e : cls K P.u^i.val * cls K Q.u^j.val =
      cls K P.u^k.val * cls K Q.u^l.val) : i = k ∧ j = l := by
    have ee : cls K P.u^(i.val+(3-k.val))*cls K Q.u^(j.val+(3-l.val)) = 1 := by
      rw [pow_add,pow_add,mul_mul_mul_comm,e,mul_mul_mul_comm,← pow_add,← pow_add,
        show k.val+(3-k.val)=3 by omega,show l.val+(3-l.val)=3 by omega,kill,kill,mul_one]
    obtain ⟨hu,hv⟩ := ram_indep P Q pq ee
    constructor <;> apply Fin.ext <;> omega
  change cls K (ramWord P Q a) = cls K (ramWord P Q b) at h
  have ht : cls K (M.twist (ramWord P Q a)) = cls K (M.twist (ramWord P Q b)) := by
    obtain ⟨u,hu⟩ := cubeEq (a := ramWord P Q a / ramWord P Q b)
      (by rw [_root_.map_div,h,div_self'])
    rw [← div_eq_one,← _root_.map_div,← _root_.map_div,← hu,map_pow,map_pow,kill]
  have step (v : Index) : cls K (ramWord P Q v) =
      cls K (M.twist (ramWord P Q v))*cls K P.u^v.2.2.val := by
    simp only [ramWord,map_mul,map_pow,P.twistU,Q.twistU,P.twistW,mul_pow,mul_assoc]
  have eq := h
  rw [step a,step b,ht] at eq
  have hk : a.2.2 = b.2.2 :=
    (sep (i := a.2.2) (k := b.2.2) (j := 0) (l := 0) (by simpa using (mul_left_cancel eq))).1
  simp only [ramWord,map_mul,map_pow,hk] at h
  obtain ⟨e1,e2⟩ := sep (mul_right_cancel h)
  exact Prod.ext e1 (Prod.ext e2 hk)

open NumberField.Units NumberField.InfinitePlace in
private theorem uniqueRam (P : Ram M p) (Q : Ram M q) : p = q := by
  by_contra pq
  let f (a : Index) := ramWord P Q a
  choose w hw using fun a => (exist_unique_eq_mul_prod K (f a)).exists
  let code (a : Index) (i : Fin (NumberField.Units.rank K)) : ZMod 3 := ((w a).2 i : ℤ)
  have bound : NumberField.Units.rank K ≤ 2 := by
    rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
    have e := card_add_two_mul_card_eq_rank K
    rw [M.rk] at e; omega
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by
    simp only [Index,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<3) bound) (by decide))
  have form (v : Index) : cls K (f v) =
      ∏ i, cls K (fundSystem K i) ^ (code v i).val := by
    rw [hw v,map_mul,map_prod]
    have tors : cls K (w v).1.val = 1 := by
      have eq := torsion_eq_one_or_neg_one_of_odd_finrank
        (show Odd (finrank ℚ K) by rw [M.rk]; decide) (w v).1
      have l : (w v).1.val^3 = (w v).1.val := by rcases eq with h|h <;> simp [h,pow_succ]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨_,l⟩
    rw [tors,one_mul]
    apply Finset.prod_congr rfl
    intro i _
    have dz : (3:ℤ) ∣ (w v).2 i - ((code v i).val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact sub_self _
    obtain ⟨k,hk⟩ := dz
    have aux : cls K (fundSystem K i) ^ (3 : ℤ) = 1 := by
      simpa using (show cls K (fundSystem K i) ^ ((3:ℕ):ℤ) = 1 by rw [zpow_natCast,kill])
    rw [map_zpow,show (w v).2 i = (code v i).val + 3*k by omega,zpow_add,zpow_mul,
      zpow_natCast,aux,one_zpow,mul_one]
  exact ne (ramInj P Q pq (show cls K (f a) = cls K (f b) by rw [form,form,e]))

private theorem Ram.residue (P : Ram M p) :
    ∃ g : 𝓞 K →+* ZMod p, ∀ b, g (M.s b) = g b := by
  let I := Ideal.span {P.a}
  have card : Nat.card (𝓞 K ⧸ I) = p := by
    change Ideal.absNorm I = p
    rw [Ideal.absNorm_span_singleton,P.hn,Int.natAbs_natCast]
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (card ▸ P.pn.ne_zero)
  have := Fintype.ofFinite (𝓞 K ⧸ I)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ I) P.pn (by simpa [Nat.card_eq_fintype_card] using card)
  let g := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
  have z (b : 𝓞 K) : g b = 0 ↔ P.a ∣ b := by
    change e.symm (Ideal.Quotient.mk I b) = 0 ↔ _
    rw [e.symm.map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  have : Fact p.Prime := ⟨P.pn⟩
  refine ⟨g,fun b => ?_⟩
  let k := (g b).val
  have dv : P.a ∣ b - k := (z (b - k)).mp (by
    rw [map_sub, map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm)
  have hv : g (M.s (b - k)) = 0 := (z (M.s (b - k))).mpr ((show P.a ∣ M.s P.a from ⟨_,P.hw.symm⟩).trans
    (map_dvd M.s dv))
  rw [map_sub,map_natCast,map_sub,map_natCast,sub_eq_zero] at hv
  exact hv.trans (ZMod.natCast_zmod_val _)

variable (M)
include M in
private theorem shape [IsPrincipalIdealRing (𝓞 K)] :
    ∃ c : ℕ, 0 < c ∧ (D m = c^3 ∨ ∃ p, Nonempty (Ram M p) ∧
      (D m = c^3*p ∨ D m = c^3*p^2)) := by
  let F := (D m).factorization.mapRange (· / 3) (Nat.zero_div 3)
  let c := F.prod (· ^ ·)
  have hd : D m ≠ 0 := by unfold D; positivity
  have good (p) (h : p ∈ F.support) := Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange h)
  have hc : c ≠ 0 := by simp [c,F]
  have cf : c.factorization = F := Nat.prod_pow_factorization_eq_self good
  have e (p : ℕ) : (c^3).factorization p = 3*((D m).factorization p/3) := by
    simp [Nat.factorization_pow,cf,F]
  refine ⟨c,Nat.pos_of_ne_zero hc,?_⟩
  have ex (p : ℕ) (h : ¬ 3 ∣ (D m).factorization p) : Nonempty (Ram M p) := by
    have pp : Nat.Prime p := by
      by_contra n; exact h (by simp [Nat.factorization_eq_zero_of_not_prime _ n])
    exact M.ram pp h
  by_cases h : ∀ p, 3 ∣ (D m).factorization p
  · left
    apply Nat.eq_of_factorization_eq hd (pow_ne_zero 3 hc)
    intro p; rw [e,Nat.mul_div_cancel' (h p)]
  obtain ⟨p,hp⟩ := not_forall.mp h
  obtain ⟨P⟩ := ex p hp
  have eq : D m = c^3 * p^((D m).factorization p%3) := by
    apply Nat.eq_of_factorization_eq hd (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ P.pn.ne_zero))
    intro q
    rw [Nat.factorization_mul (pow_ne_zero _ hc) (pow_ne_zero _ P.pn.ne_zero),
      Finsupp.add_apply,e,P.pn.factorization_pow,Finsupp.single_apply]
    split
    · subst q;omega
    · rename_i hne
      have hh : 3 ∣ (D m).factorization q := by
        by_contra no
        exact hne (uniqueRam P (Classical.choice (ex q no)))
      rw [Nat.mul_div_cancel' hh,add_zero]
  refine Or.inr ⟨p,⟨P⟩,?_⟩
  rcases (show (D m).factorization p%3=1 ∨ (D m).factorization p%3=2 by omega) with l|l
  · left; simpa [l] using eq
  · right; rwa [l] at eq

end Model

-- Estimates in the three real embeddings.
private def Ratios (R a b c : ℝ) := |a| ≤ R*|b| ∧ |b| ≤ R*|c| ∧ |c| ≤ R*|a| ∧
    |a| ≤ R*|c| ∧ |c| ≤ R*|b| ∧ |b| ≤ R*|a|

-- The two test units have embedding vectors (t,r,s) and (st,tr,rs).
private theorem ratioStep {R r s t a b c : ℝ} (hr : 7 ≤ r) (hR : r+4 ≤ R)
    (hs : r*s = -r-1) (ht : r*s*t = 1)
    (h1 : a^2+b^2+c^2 ≤ (a*t)^2+(b*r)^2+(c*s)^2)
    (h2 : a^2+b^2+c^2 ≤ (a*(s*t))^2+(b*(t*r))^2+(c*(r*s))^2) :
    |a| ≤ R*|c| ∧ (|c| ≤ |a| → |a| ≤ R*|b|) := by
  have pos : 0 < r := by linarith
  have et : (r+1)*t = -1 := by rw [hs] at ht; nlinarith
  have lt : -1 ≤ t*r ∧ t*r ≤ 0 := by
    constructor
    · apply le_of_mul_le_mul_left _ (by linarith : 0 < r+1)
      nlinarith [congrArg (fun x : ℝ => x*r) et]
    · have : t ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg this pos.le
  have ts : (t*r)^2 ≤ 1 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t*r+1 by linarith [lt.1]) lt.2]
  have big : 0 ≤ R := by linarith
  have est (z : ℝ) (hh : (r^2-2*r-2)*a^2 ≤ r^2*(r+1)^2*z^2) : |a| ≤ R*|z| := by
    have p : 0 < r^2-2*r-2 := by nlinarith
    have u : r^2*(r+1)^2 ≤ (r^2-2*r-2)*(r+4)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ r-7 by linarith) (sq_nonneg r)]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg big (abs_nonneg _))).mp
    rw [sq_abs,mul_pow,sq_abs]
    apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_right (u.trans
      (mul_le_mul_of_nonneg_left (by gcongr) p.le)) (sq_nonneg _))
  constructor
  · apply est
    have ab := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
    have sa : r*(a*(s*t)) = a := by linear_combination a*ht
    have sc : c*(r*s) = c*(-r-1) := by rw [hs]
    rw [sc] at ab
    have sa2 := congrArg (fun x : ℝ => x^2) sa
    have ub := mul_le_mul_of_nonneg_left ts (sq_nonneg (r*b))
    change (r*(a*(s*t)))^2 = a^2 at sa2
    linarith only [ab,sa2,ub,mul_nonneg pos.le (sq_nonneg a),sq_nonneg a,sq_nonneg (r*c)]
  · intro ca
    apply est
    have ca' := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr ca
    rw [sq_abs,sq_abs] at ca'
    have ab := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    have sc : r*(c*s) = c*(-r-1) := by linear_combination c*hs
    have sc2 := congrArg (fun x : ℝ => x^2) sc
    have ub := mul_le_mul_of_nonneg_left ts (sq_nonneg a)
    change (r*(c*s))^2 = (c*(-r-1))^2 at sc2
    linarith only [ab,sc2,ub,mul_le_mul_of_nonneg_left ca' (show 0 ≤ 2*r+1 by linarith),
      mul_nonneg pos.le (sq_nonneg (r*b)),sq_nonneg (r*b)]

private theorem sumBound {R a b c : ℝ} (h : Ratios R a b c) (hr : 0 ≤ R) :
    |a + b + c|^3 ≤ 27 * |a * b * c| * R^2 := by
  obtain ⟨ab,bc,ca,ac,cb,ba⟩ := h
  have aux (x y z : ℝ) (xy : |x| ≤ R*|y|) (xz : |x| ≤ R*|z|)
      (e : x*y*z = a*b*c) (bound : |a+b+c| ≤ 3*|x|) :
      |a + b + c|^3 ≤ 27 * |a * b * c| * R^2 := by
    calc
      _ ≤ (3 * |x|)^3 := by gcongr
      _ = 27 * |x| * |x| * |x| := by ring
      _ ≤ 27 * |x| * (R * |y|) * (R * |z|) := by gcongr
      _ = _ := by rw [← e,abs_mul,abs_mul]; ring
  have l := abs_add_le a b
  have u := abs_add_le (a+b) c
  rcases le_total |a| |b| with h1|h1
  · rcases le_total |b| |c| with h2|h2
    · exact aux c a b ca cb (by ring) (by linarith)
    · exact aux b a c ba bc (by ring) (by linarith)
  · rcases le_total |a| |c| with h2|h2
    · exact aux c a b ca cb (by ring) (by linarith)
    · exact aux a b c ab ac rfl (by linarith)

private theorem realBounds {R a b c q : ℝ} (h : Ratios R a b c) (hr : 0 ≤ R)
    (e : a*b*c=q) (hq : 0 ≤ q) :
    |a+b+c|^3 ≤ 27*q*R^2 ∧ |a*b+b*c+c*a|^3 ≤ 27*q*q*R^2 ∧
    |(a-b)*(b-c)*(c-a)| ≤ 4*R*q := by
  refine ⟨by simpa [e,abs_of_nonneg hq] using sumBound h hr,?_,?_⟩
  · have h' : Ratios R (a*b) (b*c) (c*a) := by
      obtain ⟨ab,bc,ca,ac,cb,ba⟩ := h
      simp only [Ratios,abs_mul]
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_right ac (abs_nonneg b)]
      refine ⟨?_,?_,?_,?_,?_⟩
      · nlinarith only [mul_le_mul_of_nonneg_right ba (abs_nonneg c)]
      · nlinarith only [mul_le_mul_of_nonneg_right cb (abs_nonneg a)]
      · nlinarith only [mul_le_mul_of_nonneg_right bc (abs_nonneg a)]
      · nlinarith only [mul_le_mul_of_nonneg_right ab (abs_nonneg c)]
      · nlinarith only [mul_le_mul_of_nonneg_right ca (abs_nonneg b)]
    have h0 := sumBound h' hr
    rw [show a*b*(b*c)*(c*a)=q*q by rw [← e]; ring,
      abs_of_nonneg (mul_nonneg hq hq)] at h0
    linarith
  · obtain ⟨ab,bc,ca,ac,cb,ba⟩ := h
    have aux (x y z : ℝ) (xy : |x| ≤ R*|y|) (yx : |y| ≤ R*|x|)
        (he : x*y*z=q) : |(x^2-y^2)*z| ≤ R*q := by
      have d : |x^2 - y^2| ≤ R * |x| * |y| := by
        apply abs_le.mpr
        constructor
        · nlinarith only [sq_abs y,sq_nonneg x,mul_le_mul_of_nonneg_right yx (abs_nonneg y)]
        · nlinarith only [sq_abs x,sq_nonneg y,mul_le_mul_of_nonneg_right xy (abs_nonneg x)]
      rw [abs_mul,← abs_of_nonneg hq,← he,abs_mul,abs_mul,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right d (abs_nonneg _)
    rw [show (a-b)*(b-c)*(c-a) = (a^2-b^2)*c+(b^2-c^2)*a+(c^2-a^2)*b by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [abs_add_le ((a^2-b^2)*c) ((b^2-c^2)*a),aux a b c ab ba e,
      aux b c a bc cb (by rw [← e];ring),aux c a b ca ac (by rw [← e];ring),mul_nonneg hr hq]

namespace Model
variable {m : ℕ} (M : Model K m)

private def energy (a : 𝓞 K) : ℝ :=
  M.j a^2 + M.j (M.s a)^2 + M.j (M.s (M.s a))^2

private theorem energy_nat (a : 𝓞 K) : ∃ n : ℕ, M.energy a = n := by
  obtain ⟨k,hk⟩ := M.fix (a^2+M.s a^2+M.s (M.s a)^2)
    (by simp only [map_add,map_pow,M.cyc]; ring)
  have e : M.energy a = (k:ℝ) := by simpa [energy] using congrArg M.j hk
  have pos : 0 ≤ (k : ℝ) := by rw [← e]; unfold energy; positivity
  exact ⟨k.toNat,by rw [e]; exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ k by
    exact_mod_cast pos)).symm⟩

include M in
private theorem reduced [IsPrincipalIdealRing (𝓞 K)] {q : ℕ} (hq : SplitAt m q) :
    ∃ a : 𝓞 K, Algebra.norm ℤ a = (q : ℤ) ∧ ∀ b, Algebra.norm ℤ b = (q : ℤ) →
      M.energy a ≤ M.energy b := by
  have ex : ∃ n : ℕ, ∃ a : 𝓞 K, Algebra.norm ℤ a = (q : ℤ) ∧ M.energy a = n := by
    obtain ⟨a,ha⟩ := M.split_norm hq
    obtain ⟨n,e⟩ := M.energy_nat a
    exact ⟨n,a,ha,e⟩
  obtain ⟨a,ha,e⟩ := Nat.find_spec ex
  refine ⟨a,ha,fun b hb => ?_⟩
  obtain ⟨k,hk⟩ := M.energy_nat b
  rw [e,hk]
  exact_mod_cast Nat.find_min' ex (m := k) ⟨b,hb,hk⟩

private theorem balanced (hm : 6 ≤ m) {q : ℕ} {a : 𝓞 K} (ha : Algebra.norm ℤ a = (q:ℤ))
    (h : ∀ b, Algebra.norm ℤ b = (q:ℤ) → M.energy a ≤ M.energy b) :
    Ratios (m+6) (M.j a) (M.j (M.s a)) (M.j (M.s (M.s a))) := by
  let R : ℝ := m+6
  have hr : 7 ≤ M.j M.x := by
    linarith [M.lo,show (6:ℝ) ≤ m by exact_mod_cast hm]
  have hR : M.j M.x+4 ≤ R := by dsimp [R]; linarith [M.hi]
  have hs : M.j M.x * M.j (M.s M.x) = -M.j M.x-1 := by
    simpa using congrArg M.j M.pair
  have ht : M.j M.x * M.j (M.s M.x) * M.j (M.s (M.s M.x)) = 1 := by
    simpa using congrArg M.j M.xyz
  have nx : Algebra.norm ℤ M.x = 1 := by
    apply Int.cast_injective (α := 𝓞 K); rw [← M.norm,M.xyz,Int.cast_one]
  have rot (z : 𝓞 K) : Algebra.norm ℤ (M.s z) = Algebra.norm ℤ z := by
    apply Int.cast_injective (α := 𝓞 K); rw [← M.norm,← M.norm,M.cyc];ring
  have aux (b : 𝓞 K) (hb : Algebra.norm ℤ b = (q:ℤ)) (e : M.energy b = M.energy a) :
      |M.j b| ≤ R*|M.j (M.s (M.s b))| ∧
      (|M.j (M.s (M.s b))| ≤ |M.j b| → |M.j b| ≤ R*|M.j (M.s b)|) := by
    apply ratioStep hr hR hs ht
    · have z := h (b*M.s (M.s M.x)) (by rw [map_mul,hb,rot,rot,nx,mul_one])
      rw [← e] at z
      simpa only [energy,map_mul,M.cyc] using z
    · have z := h (b*(M.s M.x*M.s (M.s M.x))) (by
        simp only [map_mul,hb,rot,nx,mul_one])
      rw [← e] at z
      simpa only [energy,map_mul,M.cyc] using z
  have h0 := aux a ha rfl
  have h1 := aux (M.s a) (by rw [rot,ha]) (by unfold energy; rw [M.cyc];ring)
  have h2 := aux (M.s (M.s a)) (by rw [rot,rot,ha])
    (by simp only [energy,M.cyc];ring)
  simp only [M.cyc] at h1 h2
  refine ⟨?_,?_,?_,h0.1,h2.1,h1.1⟩
  · exact (le_total _ _).elim h0.2 (fun l => l.trans h2.1)
  · exact (le_total _ _).elim h1.2 (fun l => l.trans h0.1)
  · exact (le_total _ _).elim h2.2 (fun l => l.trans h1.1)

private theorem evidence [IsPrincipalIdealRing (𝓞 K)] (hm : 6 ≤ m) {p : ℕ}
    (P : Ram M p) (q : ℕ) (hq : SplitAt m q) : Evidence m p q := by
  obtain ⟨a,ha,hmin⟩ := M.reduced hq
  let b := M.s a
  let c := M.s b
  have hab : a ≠ b := by
    intro e
    obtain ⟨k,hk⟩ := M.fix a e.symm
    have hq3 : k^3 = (q:ℤ) := by
      apply Int.cast_injective (α := 𝓞 K)
      have hsa : M.s a = a := e.symm
      have u : (k : 𝓞 K)^3 = ((q : ℤ) : 𝓞 K) := by
        have hn := M.norm a
        simp only [hsa] at hn
        rw [ha, hk] at hn
        simpa [pow_succ, sq] using hn
      rw [Int.cast_pow]
      exact u
    have kq : k.natAbs^3 = q := by simpa using congrArg Int.natAbs hq3
    have hh := hq.1.dvd_of_dvd_pow (show q ∣ k.natAbs^3 by rw [kq])
    have kp : 0 < k.natAbs := Nat.pos_of_ne_zero (by
      intro z; rw [z] at kq; exact hq.1.ne_zero (by simpa using kq.symm))
    have u := Nat.le_of_dvd kp hh
    have := Nat.pow_le_pow_left u 3
    exact (not_lt.mpr (this.trans kq.le)) (by
      simpa using (pow_lt_pow_right₀ hq.1.one_lt (show 1 < 3 by decide)))
  have hbc : b ≠ c := fun e => hab (M.s.injective e)
  have hca : c ≠ a := by
    intro e
    have t := congrArg M.s e
    rw [show M.s c = a from M.cyc a] at t
    exact hab t
  have prod : a*b*c = (q:𝓞 K) := by simpa only [ha,Int.cast_natCast,b,c] using M.norm a
  obtain ⟨t,et⟩ := M.fix (a+b+c) (by simp only [b,c,map_add,M.cyc];ring)
  obtain ⟨s,es⟩ := M.fix (a*b+b*c+c*a) (by simp only [b,c,map_add,map_mul,M.cyc];ring)
  obtain ⟨v,ev⟩ := M.fix ((a-b)*(b-c)*(c-a)) (by
    simp only [b,c,map_sub,map_mul,M.cyc]; ring)
  have vn : v ≠ 0 := by
    intro e; rw [e,Int.cast_zero] at ev
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hbc))
      (sub_ne_zero.mpr hca) ev
  have de : disc t s q = v^2 := by
    apply Int.cast_injective (α := 𝓞 K)
    unfold disc
    push_cast
    rw [← et,← es,← ev,← prod]; ring
  obtain ⟨g,hg⟩ := P.residue
  have ga : g b = g a := hg a
  have gb : g c = g a := (hg b).trans ga
  have pt : g a + g a + g a = (t:ZMod p) := by simpa only [map_add,ga,gb,map_intCast] using congrArg g et
  have ps : g a*g a+g a*g a+g a*g a = (s:ZMod p) := by
    simpa only [map_add,map_mul,ga,gb,map_intCast] using congrArg g es
  have pq : g a*g a*g a = (q:ZMod p) := by
    simpa only [map_mul,ga,gb,map_natCast] using congrArg g prod
  have pv : (v:ZMod p) = 0 := by
    simpa only [map_mul,map_sub,map_intCast,ga,gb,sub_self,zero_mul] using (congrArg g ev).symm
  have dp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp pv
  have lv : p ≤ v.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr vn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr dp)
  have rprod : M.j a * M.j b * M.j c = q := by simpa using congrArg M.j prod
  have bounds := realBounds (M.balanced hm ha hmin) (by positivity) rprod (by positivity)
  have jt : M.j a + M.j b + M.j c = t := by simpa using congrArg M.j et
  have js : M.j a*M.j b + M.j b*M.j c + M.j c*M.j a = s := by simpa using congrArg M.j es
  have jv : (M.j a-M.j b)*(M.j b-M.j c)*(M.j c-M.j a) = v := by simpa using congrArg M.j ev
  change |M.j a + M.j b + M.j c|^3 ≤ _ ∧
    |M.j a*M.j b + M.j b*M.j c + M.j c*M.j a|^3 ≤ _ ∧
    |(M.j a-M.j b)*(M.j b-M.j c)*(M.j c-M.j a)| ≤ _ at bounds
  rw [jt,js,jv] at bounds
  have cast (x : ℤ) : |(x:ℝ)| = (x.natAbs:ℝ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  simp only [cast] at bounds
  refine ⟨lv.trans ?_,t,s,v,?_,?_,?_,?_,by rw [de]; exact sq_pos_of_ne_zero vn,de⟩
  · exact_mod_cast bounds.2.2
  · exact_mod_cast bounds.1
  · exact_mod_cast bounds.2.1
  · rw [← pt,← pq]; ring
  · rw [← pt,← ps]; ring

end Model

private def block (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool
  | 0, i => if i < n then f i else true
  | k+1, i => if i < n then block f n k i && block f n k (i+2^k) else true

private theorem block_ok {f : ℕ → Bool} {n k i j : ℕ} (h : block f n k i)
    (lo : i ≤ j) (hi : j < i+2^k) (hj : j < n) : f j := by
  induction k generalizing i with
  | zero =>
    have : i = j := by simp at hi; omega
    subst i
    simpa [block,hj] using h
  | succ k ih =>
    rw [block, if_pos (lo.trans_lt hj), Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases a : j < i+2^k
    · exact ih h.1 lo a
    · exact ih h.2 (by omega) (by omega)

private def allN (n : ℕ) (f : ℕ → Bool) : Bool := decide (n ≤ 2^24) && block f n 24 0

private theorem allN_ok {f : ℕ → Bool} {n j : ℕ} (h : allN n f) (hj : j < n) : f j := by
  simp only [allN, Bool.and_eq_true, decide_eq_true_eq] at h
  exact block_ok h.2 (Nat.zero_le _) (by simpa using hj.trans_le h.1) hj

private def period (p : ℕ) (f : ℤ → Bool) (a b r : ℤ) : Bool :=
  let x := a + (r-a) % (p : ℤ)
  allN (((b-x) / (p : ℤ) + 1).toNat) (fun i => f (x + (i : ℤ)*p))

private theorem period_ok {p : ℕ} (hp : 0 < p) {f : ℤ → Bool} {a b r t : ℤ}
    (h : period p f a b r) (lo : a ≤ t) (hi : t ≤ b)
    (hr : (t : ZMod p) = (r : ZMod p)) : f t := by
  let x := a + (r-a) % (p : ℤ)
  have pos : (0:ℤ) < p := by exact_mod_cast hp
  have hx : (x : ZMod p) = r := by
    dsimp [x]; rw [Int.cast_add,ZMod.intCast_mod,Int.cast_sub]; ring
  have dv : (p : ℤ) ∣ t-x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hr, hx, sub_self]
  obtain ⟨u, hu⟩ := dv
  have lt : x < a + p := by dsimp [x]; linarith [Int.emod_lt_of_pos (r-a) pos]
  have un : 0 ≤ u := by
    by_contra! neg
    have := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) pos.le
    nlinarith
  have ub : u ≤ (b-x) / (p : ℤ) := (Int.le_ediv_iff_mul_le pos).mpr (by nlinarith)
  unfold period at h
  have z := allN_ok (j := u.toNat) h (by change u.toNat < ((b-x)/(p:ℤ)+1).toNat; omega)
  change f (x + (u.toNat : ℤ)*p) = true at z
  rwa [Int.toNat_of_nonneg un, mul_comm u, ← hu, show x+(t-x)=t by omega] at z

private def pm (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let y := pm p a k (n/2)
    (y*y*a^(n%2))%p

private theorem pm_ok {p a k n : ℕ} (h : n < 2^k) :
    (pm p a k n : ZMod p) = (a : ZMod p)^n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at h
    have : n = 0 := by omega
    simp [this,pm]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [pm, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih (show n/2 < 2^k by omega),
      ← pow_add]
    congr 1; omega

-- Cheap necessary conditions before Newton iteration.
private def gateSquare (n : ℕ) :=
  (19490925428450701459659500161946287415214734648104010957879742902801746008044598621371508326710949532761732280299117868154581357283450410705868787345491920729455943937291464384850672250809864437221834334137546764450735712911944677104503655946539350268530339873551682890073238261510285885971 : ℕ).testBit (n%1008) &&
  (168324835916203641913134266065499751027887101539253283869262559470543367286454287613763383214445206827413890703655452837648467182872287889987040285228961993419695911696860860536917966183844411778385354845679862291 : ℕ).testBit (n%715) &&
  (4341437005659545356311106875435249476073376895144305954155417450284306736590537326127758294319635 : ℕ).testBit (n%323)

private theorem gateSquare_ok (x : ℕ) : gateSquare (x^2) := by
  have one (a p : ℕ) (hp : 0 < p) (h : allN p fun i => a.testBit (i^2%p)) :
      a.testBit (x^2%p) := by
    rw [Nat.pow_mod]
    exact allN_ok (f := fun i => a.testBit (i^2%p)) h (Nat.mod_lt _ hp)
  simp only [gateSquare,Bool.and_eq_true]
  exact ⟨⟨one _ _ (by decide) (by decide +kernel), one _ _ (by decide) (by decide +kernel)⟩,
    one _ _ (by decide) (by decide +kernel)⟩

private def nonsq (d : ℤ) : Bool := decide (d ≤ 0) || !gateSquare d.toNat || decide (d.toNat.sqrt^2 ≠ d.toNat)

private theorem nonsq_ok {v d : ℤ} (h : nonsq d) (hd : 0 < d) (hv : d = v^2) : False := by
  have : d.toNat = v.natAbs^2 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hd.le, Int.natCast_pow, Int.natCast_natAbs, sq_abs, hv]
  simp [nonsq, not_le.mpr hd, this, gateSquare_ok, Nat.sqrt_eq'] at h

private def testT (p q B i : ℕ) (t : ℤ) :=
  period p (fun s => nonsq (disc t s q)) (-(B : ℤ)) B (i*t^2)

private def testRoots (p q A B i a b c : ℕ) :=
  let f := period p (testT p q B i) (-(A : ℤ)) A
  decide (3*i%p = 1) && decide ((a+b+c)%p = 0) &&
    decide ((a*b+a*c+b*c)%p = 0) && decide ((a*b*c)%p = (27*q)%p) &&
    f a && f b && f c

private theorem testRoots_ok {p q A B i a b c : ℕ} (hp : p.Prime)
    (h : testRoots p q A B i a b c) {t s v : ℤ}
    (ht : t.natAbs ≤ A) (hs : s.natAbs ≤ B)
    (h1 : (t : ZMod p)^3 = 27*q) (h2 : 3*(s : ZMod p) = (t : ZMod p)^2)
    (hd : 0 < disc t s q) (hv : disc t s q = v^2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [testRoots, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,hx⟩,hy⟩,hz⟩,ha⟩,hb⟩,hc⟩ := h
  have cast {x y : ℕ} (e : x%p = y%p) : (x : ZMod p) = y :=
    (ZMod.natCast_eq_natCast_iff' x y p).mpr e
  have ii : 3*(i : ZMod p) = 1 := by
    simpa using cast (x := 3*i) (y := 1) (hi.trans (Nat.mod_eq_of_lt hp.one_lt).symm)
  have xx : (a : ZMod p)+b+c = 0 := by simpa using cast (y := 0) (hx.trans (Nat.zero_mod p).symm)
  have yy : (a : ZMod p)*b+(a : ZMod p)*c+(b : ZMod p)*c = 0 := by
    simpa using cast (y := 0) (hy.trans (Nat.zero_mod p).symm)
  have zz : (a : ZMod p)*b*c = 27*q := by simpa using cast hz
  have prod : ((t : ZMod p)-a)*((t : ZMod p)-b)*((t : ZMod p)-c) = 0 := by
    linear_combination h1 - (t : ZMod p)^2 * xx + (t : ZMod p)*yy - zz
  have val : testT p q B i t := by
    simp only [mul_eq_zero,sub_eq_zero] at prod
    rcases prod with (e|e)|e
    · exact period_ok (f := testT p q B i) (a := -(A : ℤ)) (b := (A : ℤ))
        (r := (a : ℤ)) hp.pos ha (by omega) (by omega) (by simpa using e)
    · exact period_ok (f := testT p q B i) (a := -(A : ℤ)) (b := (A : ℤ))
        (r := (b : ℤ)) hp.pos hb (by omega) (by omega) (by simpa using e)
    · exact period_ok (f := testT p q B i) (a := -(A : ℤ)) (b := (A : ℤ))
        (r := (c : ℤ)) hp.pos hc (by omega) (by omega) (by simpa using e)
  have eqs : (s : ZMod p) = ((i*t^2 : ℤ) : ZMod p) := by
    push_cast
    rw [← h2, ← mul_assoc,mul_comm (i : ZMod p),ii,one_mul]
  unfold testT at val
  exact nonsq_ok (period_ok (f := fun s => nonsq (disc t s q)) (a := -(B : ℤ)) (b := (B : ℤ))
    (r := (i : ℤ)*t^2) hp.pos val (by omega) (by omega) eqs) hd hv

-- A zero code proves a noncube using Fermat. Other codes pack
-- two upper bounds, the inverse of three, and three linear factors.
private def traceCheck (m p q z : ℕ) :=
  if z = 0 then
    decide (3*((p-1)/3) = p-1) && decide (p < 2^40) &&
      decide ((27*q)%p ≠ 0) && decide (pm p (27*q) 40 ((p-1)/3) % p ≠ 1)
  else
    let A := z % 100000000
    let B := z / 100000000 % 100000000
    let w := z / 10000000000000000
    decide (27*q*(m+6)^2 ≤ A^3) && decide (27*q*q*(m+6)^2 ≤ B^3) &&
      testRoots p q A B (w%p) (w/p%p) (w/p/p%p) (w/p/p/p)

private theorem traceCheck_ok {m p q z : ℕ} (hp : p.Prime) (h : traceCheck m p q z)
    (he : Evidence m p q) : False := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_,t,s,v,ht,hs,ht',hs',hd,hv⟩ := he
  unfold traceCheck at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    have e : (t : ZMod p)^3 = ((↑(27*q : ℕ)) : ZMod p) := by simpa using ht'
    have tn : (t : ZMod p) ≠ 0 := by
      intro h0
      apply h3
      apply Nat.mod_eq_zero_of_dvd
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← e,h0]; norm_num
    have e1 := pm_ok (p := p) (a := 27*q) (k := 40) (n := (p-1)/3) (by omega)
    rw [← e,← pow_mul,h1,ZMod.pow_card_sub_one_eq_one tn] at e1
    apply h4
    exact ((ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using e1)).trans
      (Nat.mod_eq_of_lt hp.one_lt)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact testRoots_ok hp h.2
      ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
        (ht.trans h.1.1))
      ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 3 ≠ 0)).mp
        (hs.trans h.1.2)) ht' hs' hd hv

private def rootCheck (m q x : ℕ) :=
  decide (D m % q ≠ 0) && decide (x^3%q = (m*x^2+(m+3)*x+1)%q)

private theorem rootCheck_ok {m q x : ℕ} (hp : q.Prime) (h : rootCheck m q x) : SplitAt m q := by
  simp only [rootCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨hp, ?_, x, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]; exact h.1
  · simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h.2

private abbrev Mask := ℕ × ℕ × ℕ
private def validMask (u : Mask) :=
  let q := u.1
  decide (Nat.Prime q) && decide (q ≤ 269) && decide (u.2.1 < 2^q) &&
    allN q (fun j => !u.2.1.testBit j || rootCheck j q ((u.2.2 >>> (9*j))%512))

private theorem validMask_ok {u : Mask} (h : validMask u) {m : ℕ}
    (hm : u.2.1.testBit (m%u.1)) : SplitAt m u.1 ∧ u.1 ≤ 269 := by
  simp only [validMask,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hl⟩,_⟩,hf⟩ := h
  have h0 := allN_ok hf (Nat.mod_lt m hp.pos)
  simp only [hm,Bool.not_true,Bool.false_or] at h0
  obtain ⟨_,hn,x,hx⟩ := rootCheck_ok hp h0
  simp only [D, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod] at hn hx
  exact ⟨⟨hp,by simpa only [D,Nat.cast_add,Nat.cast_mul] using hn,x,hx⟩,hl⟩

private def ones (n : ℕ) : ℕ := (1 <<< n) - 1

private theorem testBit_ones (n j : ℕ) : (ones n).testBit j = decide (j < n) := by
  unfold ones
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem ones_lt (n : ℕ) : ones n < 2^n := by
  unfold ones
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.sub_lt (Nat.two_pow_pos n) (by decide)

private def rotMask (q a s : ℕ) : ℕ :=
  ((a >>> s) ||| (a <<< (q - s))) &&& ones q

private theorem rotMask_lt (q a s : ℕ) : rotMask q a s < 2^q := by
  unfold rotMask
  exact lt_of_le_of_lt Nat.and_le_right (ones_lt q)

private theorem rotMask_testBit {q a s j : ℕ} (ha : a < 2^q) (hs : s < q) (hj : j < q) :
    (rotMask q a s).testBit j = a.testBit ((j + s) % q) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le s) hs
  unfold rotMask
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      testBit_ones]
  rw [decide_eq_true hj, Bool.and_true]
  by_cases hjs : j + s < q
  · have hlt : ¬ (j ≥ q - s) := by omega
    have hmod : (j + s) % q = j + s := Nat.mod_eq_of_lt hjs
    have hfalse : decide (j ≥ q - s) = false := decide_eq_false hlt
    rw [hfalse, hmod]
    simp only [Bool.false_and, Bool.or_false]
    rw [Nat.add_comm s j]
  · have hge : j ≥ q - s := by omega
    have hbit : a.testBit (s + j) = false := by
      apply Nat.testBit_lt_two_pow
      calc a < 2^q := ha
        _ ≤ 2^(s+j) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmod : (j + s) % q = j - (q - s) := by
      have h1 : j + s = (j + s - q) + q := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [decide_eq_true hge, hmod, Bool.true_and, hbit, Bool.false_or]

private def tile (q a W : ℕ) : ℕ → ℕ
  | 0 => a &&& ones W
  | k+1 =>
      let w := tile q a W k
      if 2^k * q < W then (w ||| (w <<< (2^k * q))) &&& ones W else w

private theorem tile_testBit {q a W : ℕ} (ha : a < 2^q) (k j : ℕ)
    (h : (tile q a W k).testBit j) : a.testBit (j % q) := by
  induction k generalizing j with
  | zero =>
    simp only [tile, Nat.testBit_and, testBit_ones, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have hb : a.testBit j = true := h.1
    have hjq : j < q := by
      by_contra! hj
      have hh : a.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hj)
      rw [hh] at hb
      exact Bool.noConfusion hb
    rwa [Nat.mod_eq_of_lt hjq]
  | succ k ih =>
    rw [tile] at h
    split at h
    · simp only [Nat.testBit_and, testBit_ones, Nat.testBit_or,
        Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      rcases h with ⟨hbit, hjW⟩
      rcases hbit with hw | hshift
      · exact ih j hw
      · have e : (j - 2^k * q) % q = j % q := by
          conv => rhs; rw [← Nat.sub_add_cancel hshift.1, Nat.add_mul_mod_self_right]
        rw [← e]
        exact ih (j - 2^k * q) hshift.2
    · exact ih j h

private def W : ℕ := 20001

private def windowMask (u : Mask) (k : ℕ) : ℕ :=
  let q := u.1
  tile q (rotMask q u.2.1 ((k * W) % q)) W 15 &&& ones W

private def windowUnion (k : ℕ) : List Mask → ℕ
  | [] => 0
  | u::us => windowMask u k ||| windowUnion k us

private theorem windowMask_ok {u : Mask} (hu : validMask u) {k j : ℕ} (_hj : j < W)
    (h : (windowMask u k).testBit j) :
    u.2.1.testBit ((k * W + j) % u.1) = true := by
  simp only [validMask, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨⟨hp,hl⟩,ha⟩,hf⟩ := hu
  have h1 : (tile u.1 (rotMask u.1 u.2.1 ((k * W) % u.1)) W 15).testBit j = true := by
    unfold windowMask at h
    simp only [Nat.testBit_and, testBit_ones, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1
  have ht := tile_testBit (rotMask_lt u.1 u.2.1 ((k * W) % u.1)) 15 j h1
  have hjq : j % u.1 < u.1 := Nat.mod_lt j hp.pos
  have hs : (k * W) % u.1 < u.1 := Nat.mod_lt _ hp.pos
  have hr := rotMask_testBit ha hs hjq
  have hbit : u.2.1.testBit (((j % u.1) + (k * W) % u.1) % u.1) = true := by
    rw [← hr]
    exact ht
  have hidx : ((j % u.1) + (k * W) % u.1) % u.1 = (k * W + j) % u.1 := by
    calc ((j % u.1) + (k * W) % u.1) % u.1
        = (((k * W) % u.1) + (j % u.1)) % u.1 := by rw [Nat.add_comm]
      _ = (k * W + j) % u.1 := (Nat.add_mod (k * W) j u.1).symm
  rwa [hidx] at hbit

private theorem windowUnion_ok {us : List Mask} (h : us.all validMask) {k j : ℕ} (hj : j < W)
    (ht : (windowUnion k us).testBit j) : ∃ q, q ≤ 269 ∧ SplitAt (k * W + j) q := by
  induction us with
  | nil => simp [windowUnion] at ht
  | cons u us ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [windowUnion, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with a | a
    · have hbit := windowMask_ok h.1 hj a
      have hmm := validMask_ok h.1 hbit
      exact ⟨u.1, hmm.2, hmm.1⟩
    · exact ih h.2 a

private def splitMasks : List Mask := [
  (5,2,1536),
  (7,4,1310720),
  (11,84,144115806552981504),
  (13,6176,3248354663084837841722330056753152),
  (17,18569,1105917701366604207991923865184467157002),
  (19,73993,178405964080547477229083288106033915921170448),
  (23,85584,446016435241274408126581897015186483518111744),
  (29,408973360,130619469804936406379462863828870845774039002696527167923207000510149173444608),
  (31,218253334,367890690112756087176466267543542963934908658769256590271062974753175251968),
  (37,23632947213,2868157114979606598904153895125304333518830763805573322633181267247467737729428636431260844064),
  (41,1660611596960,87015337490663313159426614075037257162855710932939076999829922819659020557196298986953271893529425302788243456),
  (43,6702633079344,11738354018835538591095525802715790365749564008996947572401616034308781251857066147794084994966188495087388172746752),
  (47,9964525060370,11662993874057989755493495617052000529728428135981069714479530401401570521564274855419816508771277940719827693569323520),
  (53,1832499370207755,99105596631333472810240354355591157874795274302741774474032891641194273274213801199959416697084157618167872658423487279176716847895560753),
  (59,112329889467392,2373438823958276516981492332405126221098516081248145899038147603552683782218172222287869481915477258047462686986401241913884672),
  (61,2962245204249216,43168706471150360156470165834320358576939289739844477906178451293792200834455751906620965748679519450068736570392920862834423749190229164032),
  (67,255756614379398016,1691063764608813517527607174531552432961881764106592170454512900854331231942027109051434438389588473683083769532376054426262886131184692444560301229743276032),
  (71,2119164305614439534825,232261698301791247068061131280841951530050582724348368423001944891056804776772711364250042349985250134264282760266742666458701108048670408762420684011804384136262806292749801799006420346077214),
  (73,1994717512367942476315,258872002375724195471450842038141147441945561444950200236227674151478877638549149239059494898755163815901375852814343280518493049353925768150166972230251699433802876999726972638159561539224610),
  (79,38158892491219049587970,11443791413695551933984912184209361914132265234325161894820390730542412396151127529894212297274356894759940029403877174732529758961221950923712942194663484439191568700114281214448172320632968898420160887808),
  (83,8198438841235489929089062,82619353173951267909270495850251959274594226136139509972103048439200017167261544028693280199833550654125202782765736084950076843868665611693881028554925514434995853286098347442158783645152381252116488434974962741145954966528),
  (89,87956438566452672029835657,7551448043887950542584435290958454622728026315822661838146924886851439371245546799075780540817066962032253895637334733392544837361232683125712110305625997431064857377873010269195421384799391608727411318535821403110547845804328027684905),
  (97,120901346679141600900203770544,5060186462883629438900609923740156658386924835101252933023433857286566559866393475824234856199816773277296438345695488729252931415664479346401535810145520253940167532715307591548741615844195760773483564110385003241606077144550246150800100402532688330198486089728),
  (101,27257339388848852635698741456,30968666554838630309245463665635505015554428956404873805331966607557517358228965003435166610864012056997579891079045262835945009002932541610064646463525232145474852964191677094843970613472314229015945155944955761776429529327672566082202758838109301815377920),
  (103,1051125960283384459303296386134,1355689419091693059008015735333783498455026392144837736154939558921544188225606989009588123568799515618973419352302381286316196142282228467840984107710592049240272057467691161360770886643836411023659579616801877007279351839288145597023872098893195363278949822062362649088),
  (107,27890876817847242505604657586189,57505945094876366364777649424702171463254482506492767161011088993823272195850447760039527390042780425831085067003706934152489019161919519778612056016761002995307535663814415796626893872688407592706926433276278381169099940484683525974215419098357181101656293897172166016363159438229564),
  (109,132313674285524451671813785158411,15704088273695534862117928794820716711778761146200650432362040650760563145373233739470333262351355991782053844174605777205423180090752732459352713315179486215530198351167906108637459195687463326049042945299365386560447420489856267447075325389928841901813797883156288227907636488780493408854),
  (113,8153867891999058999603489468387364,217253727654282812137119377068343366582942548675017485417655677187446596344672564164725442177348631857855480667748088105427942288047980310128148863754217377353587820881293749072406953782984593612812382528384057611791959220193983404398641260822658152094691872211511015557024394995612555105340805455633711104),
  (127,152629110234294580005261672656113391977,15447911544728291230466646338214691391876686175551418943587137100581958734793977918888351083538048993123863039353816458980293944611896218378224880508583944906775717354762132612450096095398621594694125947193573226718736236819530402067896653376774764140329918826598030713861430268599529473450423684159667632170023310523305463217694281262740537458),
  (131,179832860662343269087174185756720801218,11589288607043686671847869042644104747205362823769610326071214653159926578322139003222863922592353845014968041350572722705084301305163570583583454808768058015841317607927400998839107750098269067219343421763644269921867092453092612408208393911475708406077380654384834579703179819848206055889478598861003608912470482983783519300304792123419385723904),
  (137,1917466715846543374983946877308129288912,1747926657308353375495608378083217983185119144571299526709283078979878233513561340487271058983238196002567993383529413875680960513290319672901495959468511460360824450574431673931948717098107854821246811514180196351466801571452390021798569099051598092153304034392383805190708759401149834044734193027606614961306323677047551949119449206098760946658584821760),
  (139,525768927884842224679337940975350740824352,8349715531400495953959761460523846616309330725597673751129916549270065712935669941575096225240289816916469780989879137959847667377358813738449555573139363925844520691973604091195996798070434592067533584037860703433515881059380114958443170279432683871702581447102821748323464305268605501898258402674666819524310980249679507849213520371265664521613788373389363860625801904914432),
  (149,7423668248364037390661656142488544458368336,473563495566832958613765575118360053775370705974730592611374319963371043905488884787383521062855830035955869680833754854183263899470544349845347448927197618184286404558131170621730452826510138781877706199480421466662158350786341795731250262737884061188638217380153735389389764902709384392927488294770118619243820769884811783627788743221510038878778758065512336333066280379711086168899584),
  (151,273211847488830702942117820003990919252623430,24575222202473906427179597681508135124383530038641196016264807821508280986774885233425132716136848739897207222163577946650715759371606455746475848662956637056836213394811479540512838444646488310606176224660758389801347203690617192581841686136626863834234061759833827159229043979566416777115033617262895944170922509472205110190555210927548382318522374909551536986990049108432762454073111326818203897344),
  (157,11607660664639551538332637647722903364816865410,336437348089376496821478580563765690139558005804868209699208848682622588064183309197107648855420275369066854809746288504780322240272869730563738482958583643159202083766741414156461305634180587543838290453105105820300347826760948961396574635883886309352448952467636497785774927022952144604640732301995380793369288622385764336537308000282469785560537616650033551375792130155725551425817698712263600967147870496074306048),
  (163,2009645039043068701379361999137175750006241722381,2798879950908892492385792118613362986815387830051047217041375516853052538972437312869558584148768676396708607262384569967385294785115632750490970940693611031287289363902208185436934770197998602893902498754298630056747409095824032165219952752637121679355759364635404154770655226041409934176712807505250099344663013811677311875238364668343765292307877020000322808369036765507350374366226814429167452236442998814710705334174531821271777435),
  (167,141179955664704943478790202758214098398948928705312,67018422527965869149373368820838801840832004618750827778420845337990800536872720174501511930117595669049582711956574291646813989965276791896151767935840614280341610739441048295127022850392034280709062814524009214649078537125474468280620168923769154813779563406986824256617129646288701908397053098590857459901616439828482194719863894859443467599296863462914681705050329467113128407818591195760718787818158360414688743029262233791680371380753257193275392),
  (173,16216396665638988521090107413963715942500664919680,428741428240017469538714676670133546215876224847783943327753481496548533160079348302069065321731212008592387657645733679223065756325341783646349388501799017244016416110110800217484475987506680197561430568188036426962030745564520442704074099336451035673753500597576351618478074439917889707355848031218746251970652727702766861238472305910854455027272368991072671571496672178807081551016013333147636098518938228890497093960683282444578912580141056),
  (179,138435698106279575946218178467954542416272442674839709,97695952384789706541802967218918064062757937616431861035184788432652577793491790065262667172266492523274451048987967818102042979055762194576834818535470915863054231085855204708268068072715247004786679176969900623263948871422354291779409454916295112819536804550433355308573080424723031613482803286996297524998760819160543706693656289310656089069630897124774642288204516876585388142703054100276664518821006681864656411552875574296442577665944848940688779554390691993328960534216803),
  (181,2940123319204624123343309179613279980094755296321344107,4675267584161572812000117450003728778564654205324503957926534968015171035155685462435126600853654579607317177752865865614012285776939735554081881363899705704299149201688935102635185325250244646410816676746230636800548562522503428156582498118964704843948638752636358946134447182094351903115823539192629429495037746238092107818271609007112624009355311374206702883780741426079171712207756456264369443270467700611328487654257935629617708246062573872257605897628885804597877642066575736287867469),
  (191,127019165898340939143873793871015053498641198623708450452,67190159049399690656170686203880412966205711203734951124158171933150080802052399836530178999654081072875518761132035980901684682306849723213948079821801015165141952310488484660927963233959113195141698661243130893891728710837048138521351851875798182607122698747649272514875225539129448922276237132149290737892333148756670028676109782304662851879085754238033093051283867359485296763748719395935498596026522560295006475988448944440387311570709190753972524004112849132769144047274438549523866702631671107420160),
  (193,108089788972249374107924781241706153006965583913158740752,129340180398254382756197057358989568523052780079148387350619001492803562556804048865631537127202569541870657756239164334071439498829781046585030377309942947610701235298924552085769929205292229405312730785531090118983109032963110799613107820014083134113559285321835253803031160835292560026816918609261300887441205839392824094436819936955198317084633715354572528703911422713330620522986249756181835343136017615262464157145386282645760030363898414030603082772941355329530770198615684500157219380807469331644416),
  (197,186357607958360656450209996840787195750004213589790158753901,164480081929330885718254571900135924526897364588639616681952299060756189032016522358898398461381967436094250559922134086947983926748140591552010254556882871317031837576039676345235398143231335527195119625146280354904587952544179426830064244004812275214816170843425788301416425538217108027472882370801097647775114082193231703141884013874178299537135239154549178375322356123475792044890959301677484167002147001214229577234053058992122364455855365979268838247714402163282440542020004729924278272889732037177367907088060804509369109053603),
  (199,120211153691377318953794303880417337597911245371591664413849,164274230559894520149103497735812311633424195279797926558317286066646807441067907594086619078038233586022424999248367478305820602766001172981466329626018062941645010291574759382107457800209133299718765807962639142957401833350419841894788036028091092025778240608145875605328199257579115947174514639432256228850202750565854563797565026820466763165187288500015711554930749731586898868235236764903153773057676774126813414547509020357551432738967675698093071939838741583285880216086789572288473381849923320917465436333398511347691966955713),
  (211,2507941655858067553951666374089117767961508058265689185812257328,9850981919570259309518665551561441040464796065294201025728927685510847672405259132970245386476996702667781914937368315520476170342008120353326392191416288772367657935451968782613086436185554641000434511723640003715711471603233494087214181710853606370481122518031011111927596075332907758756802796605092209937405880621367519348119238997566309802827118523907132263634682800103127510947006569226986608668698299450800986953072179580874133826115872025492100067022076506055873282262510683722309076792211491336756305084293136223854271841785765912907804094408170178539031155965952),
  (223,10283184184672516617643275149714757174475366074405127297375409411248,6063677356555367255158925496911182977113529811040272753108401101951821428613639523099173221424476068751393694600654943728093960930414216221317137692507235789664813146066445277750170515754433001466558989934115013812244571378369148086016431594050116074705011029345669721339576862938401839456592668877592410150230917916835312539551347573291427815381294575875066477075765298944477376470548436641173031084078143269205884447592681925749435212638730214886468843583480554591179142495490724370343479468537871899978902241554921939990600085197298784142087165805743727393973202102285036064815966763900522861539885056),
  (227,7547216602190490548952469888545091113359906028469035492445908151236,4420303176858656496047197928039425905377876109204124712021754085612041932114817913819003723558598068364103479037986901975290087911176129372228996209143385522387903840115802830993233983944011096572979429561552355282769580221507356336404728948305251557796015718624735268762207088945587653857983749032196718923536288394729965084265275503284388990473108025675273227992368089997575615301863370257568300018834119466770112997622693271267280836474005079278566392590014834314811076900953525015682679578387080636619083490393003034019514396414688013039475875696097581191849127305673427274122458792660862769838161920),
  (229,83430783470535917515799288861240260858837201132441950930422802473158,702717767798334791989885814055714527741701216255828326164927739235292546496788169487991425613277310554950588200564582736753254567543225177410507704462309050464674607517402994043413865190685044323261533640407545868880409183656637877085972334137380017434556926541970501482959765981967202877998186614391049827855224089539510372405561081582930411982120319331069454458130381821365508592711012720622053834482424771010663238831593912080121738518375068046420032101718405130803327499607952967732471265722947452966125924147470082285471230628129641509309021652604375821350909205599728201814030188163501299140184534632742400),
  (233,2916783533965896732826363480056456647804404370717256315330775894492699,14155432100607354965225976909154704217237453802056164482018589157634745744229993374785997031216332540124370799027019814119465813188365559490774154438058922290393689058548305577158885049990704147751657376737434580539961196589141144073980124622262913009591334890826706330362626970464526966667933776068252344875889113788277655887297806369908419254978780481559341831849198675571260928680209058473780497161360427818173369519362559441259300747420892168178203243253698867754490060340375270916734030688920388051939297003041620748987165634095786174812492386235386617314122589766653841066718860722759969782004889092095893557906302368945),
  (239,749413226883645780079000366028533626836312864391307786244598699145712934,127030689920544043856104400499778855352142201885202036177687580090629308858430670367944534551268331488840821300450031217011865847181125210136826549102527828018252994076279054741720454101071378939265894377133704236429369442044113887196070583223281852196773069586702673165571525486386647484135358728221710721859816254085610069021278821100886081454984492257719417206304521187158967195881548408788261637953824115499248771292978260755197656551999497456243763750534543495329440192994741333631992944860231249809316513416495094515396576515864546244595974439196750956151692106382370256520508656019807454597948016055986381749536599109562945453183749001417216),
  (241,9705796816942974277456185992138548885187803289097166975550725027793728,4512712427832947221633637668732798205840991153577926502578265684596001604443048832739748335537794461868388143057655851984994717407887222050969957433719096210184859884737674783477328173434017243846465949532135245443093986236265566273679727423782848604052228370183970226322755244494867311390274997119289543484683379218921945876593045685123493113340571201371572805322611076121091610444220389227166807024625103841278975612489886028791074406328505479233050675169332692536549186056354406113232258888475347688017446703395733459101223258896843369567278912912296526689899070014581611610840506578675340598565288670647616040490982360697798656),
  (251,3276290109763587719878747159222449879203583918535010894461574476356091254009,42642288493224361138432577823161569348059773564110060448611864265368301614547717204607165425053285509881331544396545276981932705552577374935088245282007207379926761244983911009055256492010805345111301129638092551150268991227399246678138063337134778832240388204797790654206157893076508161421663826647227953598611497422994438447934799967772456178809893200166829690720221577682424505833175605965209720931229902282392300432563311881606496695203310018676471934962858838671422562616543561832887118550947745017574875314320017997437412134670495076446900531350937108444845787296181212164507104937473071115121762983021714473924515040835922618963658658579645816713818483875711782985154953411),
  (257,624387443894924441449994392676346472930992374029299070426417895460442424128,186217131136574261217725662583110986636582685081946984332391250728858862118789446387246457590981866684054363905025220872262631020843746263061842040720243867526054932127294587377122324798409161049432919256691013090658104714957904187150563608269405435194648393398863010923344461189877662898661282854783766479779941983368929181051081505810250646890033258487564227861254140805365046016381861736986551890405874948204390560513008534032472394110234538928595575647701953808965877271015196706253430409570904982348335005663763594439603853487015026871764760761681944544127354791860885687195906999303167835515542941168593686433958896555866186246139612714187758909435263983302428699131904),
  (263,36206232020313310339583070938774047838845671654994469633014308494037657977152,1413217469956693432709944347546384202078955085537613897237724222610503199239450852548379067414904218477886778732272466097260813576648856229588055064901356624440050554461150851393782256650188123825450156711369030905832709515970807733243685930001369319455155087315254523360976605955240048873777912348987284283452506088801366450149690173667036409871102178504559282061219596249291879646679400977246287207535713071606035737038288430659827654816021565541878261340632361466592372533750375360339313782417174081146538781145864955360754744860133294426023623610286906558703322600109593822965519804187820247428886506451636355060677601982141074407009410118839006047570969373119668513854997530289087971328),
  (269,141291226188815070909464393717648508089127944737810120536761378249607049329991961,676335959731349867210001832451786688806364855220443528283156203257208083411715810755575646024719609328827665667261521453722081652853214853878359038673974192866313178334365792778741505298290563109173688190436456138425981074796541932124601045317082165780106978992873370807430082523075626568775068786543051921705858791085521941945974365940950337374226082947110536102230437209674012823000759759852135237628196513554852854979432020723138739668878532598091132358880318563958257655448329633417692965665423577788805420368928473767593899968090972766550857645164707403132125127545145929976565847854743382666260739642767571647231922031306333803857994577819718553349875858455206640964222393940249271451529650716182827345983861558345962)]

private theorem maskOK : splitMasks.all validMask = true := by
  rw [List.all_eq_true]
  intro u hu
  simp only [splitMasks, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private def windowCheck (us : List Mask) (k : ℕ) : Bool :=
  if k = 499 then
    decide ((windowUnion k us &&& ones 19502) = ones 19502)
  else decide (windowUnion k us = ones W)

private theorem win0 : ∀ j, j < 20 → windowCheck splitMasks (0 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win1 : ∀ j, j < 20 → windowCheck splitMasks (20 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win2 : ∀ j, j < 20 → windowCheck splitMasks (40 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win3 : ∀ j, j < 20 → windowCheck splitMasks (60 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win4 : ∀ j, j < 20 → windowCheck splitMasks (80 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win5 : ∀ j, j < 20 → windowCheck splitMasks (100 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win6 : ∀ j, j < 20 → windowCheck splitMasks (120 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win7 : ∀ j, j < 20 → windowCheck splitMasks (140 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win8 : ∀ j, j < 20 → windowCheck splitMasks (160 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win9 : ∀ j, j < 20 → windowCheck splitMasks (180 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win10 : ∀ j, j < 20 → windowCheck splitMasks (200 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win11 : ∀ j, j < 20 → windowCheck splitMasks (220 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win12 : ∀ j, j < 20 → windowCheck splitMasks (240 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win13 : ∀ j, j < 20 → windowCheck splitMasks (260 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win14 : ∀ j, j < 20 → windowCheck splitMasks (280 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win15 : ∀ j, j < 20 → windowCheck splitMasks (300 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win16 : ∀ j, j < 20 → windowCheck splitMasks (320 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win17 : ∀ j, j < 20 → windowCheck splitMasks (340 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win18 : ∀ j, j < 20 → windowCheck splitMasks (360 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win19 : ∀ j, j < 20 → windowCheck splitMasks (380 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win20 : ∀ j, j < 20 → windowCheck splitMasks (400 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win21 : ∀ j, j < 20 → windowCheck splitMasks (420 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win22 : ∀ j, j < 20 → windowCheck splitMasks (440 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win23 : ∀ j, j < 20 → windowCheck splitMasks (460 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel
private theorem win24 : ∀ j, j < 20 → windowCheck splitMasks (480 + j) = true := by
  intro j hj
  interval_cases j <;> decide +kernel

private theorem windowCheck_ok {k : ℕ} (hk : k < 500) : windowCheck splitMasks k = true := by
  let r := k % 20
  let d := k / 20
  have hr : r < 20 := Nat.mod_lt k (by decide)
  have hd : d < 25 := by
    dsimp [d]
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 20)]
    omega
  have hk' : k = d * 20 + r := by
    dsimp [d, r]
    have hdm := Nat.div_add_mod k 20
    rw [Nat.mul_comm 20 (k / 20)] at hdm
    omega
  interval_cases d
  · rw [hk']
    exact win0 r hr
  · rw [hk']
    exact win1 r hr
  · rw [hk']
    exact win2 r hr
  · rw [hk']
    exact win3 r hr
  · rw [hk']
    exact win4 r hr
  · rw [hk']
    exact win5 r hr
  · rw [hk']
    exact win6 r hr
  · rw [hk']
    exact win7 r hr
  · rw [hk']
    exact win8 r hr
  · rw [hk']
    exact win9 r hr
  · rw [hk']
    exact win10 r hr
  · rw [hk']
    exact win11 r hr
  · rw [hk']
    exact win12 r hr
  · rw [hk']
    exact win13 r hr
  · rw [hk']
    exact win14 r hr
  · rw [hk']
    exact win15 r hr
  · rw [hk']
    exact win16 r hr
  · rw [hk']
    exact win17 r hr
  · rw [hk']
    exact win18 r hr
  · rw [hk']
    exact win19 r hr
  · rw [hk']
    exact win20 r hr
  · rw [hk']
    exact win21 r hr
  · rw [hk']
    exact win22 r hr
  · rw [hk']
    exact win23 r hr
  · rw [hk']
    exact win24 r hr

private theorem covered (m : ℕ) (h : m ≤ 10000000) : ∃ q, q ≤ 269 ∧ SplitAt m q := by
  let k := m / W
  let j := m % W
  have hW : W = 20001 := rfl
  have hdecomp : k * W + j = m := by
    simpa [k, j, Nat.mul_comm] using Nat.div_add_mod m W
  have hjW : j < W := Nat.mod_lt m (by decide)
  have hk : k < 500 := by
    dsimp [k]
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < W)]
    omega
  have hchk := windowCheck_ok hk
  unfold windowCheck at hchk
  have ht : (windowUnion k splitMasks).testBit j := by
    by_cases hklast : k = 499
    · have hj : j < 19502 := by
        have hd := hdecomp
        rw [hklast] at hd
        omega
      rw [if_pos hklast] at hchk
      have heq : (windowUnion k splitMasks &&& ones 19502) =
          ones 19502 := of_decide_eq_true hchk
      have hmask : (windowUnion k splitMasks &&& ones 19502).testBit j := by
        rw [heq]
        simp [testBit_ones, hj]
      simp only [Nat.testBit_and, Bool.and_eq_true] at hmask
      exact hmask.1
    · have hj : j < W := hjW
      rw [if_neg hklast] at hchk
      have heq : windowUnion k splitMasks = ones W := of_decide_eq_true hchk
      rw [heq]
      simp [testBit_ones, hj]
  obtain ⟨q, hq, sp⟩ := windowUnion_ok (us := splitMasks) maskOK hjW ht
  exact ⟨q, hq, by rwa [hdecomp] at sp⟩

private theorem impossible_of_noBad (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4)
    {n : ℕ} (h : 6 ≤ n) (upper : n ≤ 10000000) (hn : ¬ Listed n)
    [IsPrincipalIdealRing (𝓞 (L n))] : False := by
  obtain ⟨M⟩ := makeModel n h
  obtain ⟨c, hc, e⟩ := M.shape
  have hev : D n = c ^ 3 ∨ ∃ p : ℕ, p.Prime ∧ (D n = c ^ 3 * p ∨ D n = c ^ 3 * p ^ 2) ∧
      ∀ q, SplitAt n q → Evidence n p q := by
    rcases e with e | ⟨p, ⟨P⟩, ep⟩
    · exact Or.inl e
    · exact Or.inr ⟨p, P.pn, ep, M.evidence h P⟩
  have hd : c ^ 3 ∣ D n := by
    rcases hev with hD | ⟨p, _, hD | hD, _⟩ <;> rw [hD] <;> simp
  have hub : c < 46417 := by
    have hle := Nat.le_of_dvd (show 0 < D n by unfold D; positivity) hd
    have hDn : D n ≤ D 10000000 := by unfold D; gcongr
    by_contra! hge
    have hpow := Nat.pow_le_pow_left hge 3
    unfold D at hle hDn
    omega
  by_cases hc1 : c < 14
  · exact h1 covered n c hn upper hc hc1 hev
  · by_cases hc2 : c < 1024
    · exact h2 covered n c hn upper (by omega) hc2 hev
    · by_cases hc3 : c < 20224
      · exact h3 covered n c hn upper (by omega) hc3 hev
      · exact h4 covered n c hn upper (by omega) hub hev

end
end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_18802_R1.H2 := by
  intro h1 h2 h3 h4 m lo hi hn
  have h : 6 ≤ m := by
    by_contra! u
    interval_cases m <;> apply hn <;> decide
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
  by_contra bad
  have : IsPrincipalIdealRing (NumberField.RingOfIntegers (OMA.S_arxiv_2603_18802.L n)) := ⟨fun I => by
    by_contra notP
    exact bad ⟨I, notP⟩⟩
  exact impossible_of_noBad h1 h2 h3 h4 (n := n) (by omega) (by omega) hn

end OMA.R_arxiv_2603_18802_R1_H2_R1
