import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3
import Mathlib

/-
# Balanced contact data for the determinantal conjecture

Credit: @iKzN
Source: the simultaneous contact formulation of @yuka30240 in R3.
We adapt the one-factor expansion and the determinant expansion of R3.

We derive the two frame balance equations and exclude collinear left
vectors. Keep only the imaginary gap and one complex transverse
coordinate per slot, omitting two independent left slots. Carathéodory
in this smaller space gives at most 4n - 2 active permutations.
We retain all the original gap inequalities, including those outside the support.
-/

open Matrix Finset
namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1

def H1 : Prop :=
  ∀ (A B I : Type) [Fintype I] [AddCommGroup B] [Module ℝ B] (s : Set A)
    (v : A → B) (L : B →ₗ[ℝ] (ℝ × (I → ℂ))) (z : B),
    z ∈ convexHull ℝ (v '' s) →
    ∃ (J : Type) (_ : Fintype J) (p : J → A) (w : J → ℝ),
      Fintype.card J ≤ 2 * Fintype.card I + 2 ∧
      (∀ j, p j ∈ s) ∧ (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧
      ∑ j, w j • L (v (p j)) = L z

def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ))
    (c : ℂ) (x : n ⊕ n → ℂ × ℂ) (d : ℝ) (u v : n),
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    let a (i : n) := x (.inl i)
    let b (i : n) := x (.inr i)
    0 < d → (∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1) →
    (∀ σ, d ≤ (G σ x).re) →
    (a u).1 * (a v).2 ≠ (a u).2 * (a v).1 →
    (∑ i, (a i).1 * star (a i).1) = ∑ i, (b i).1 * star (b i).1 →
    (∑ i, (a i).1 * star (a i).2) = ∑ i, (b i).2 * star (b i).1 →
    ∀ (J : Type) [Fintype J] (p : J → Equiv.Perm n) (w : J → ℝ),
    Fintype.card J + 2 ≤ 4 * Fintype.card n →
    (∀ j, (G (p j) x).re = d) → (∀ j, 0 < w j) → ∑ j, w j = 1 →
    (∑ j, w j * (G (p j) x).im) = 0 →
    ∃ i, i ≠ Sum.inl u ∧ i ≠ Sum.inl v ∧
      (∑ j, (w j : ℂ) * (star (x i).2 * G (p j) (Function.update x i (1,0)) -
        star (x i).1 * G (p j) (Function.update x i (0,1)))) ≠ 0

section

variable {n : Type} [Fintype n] [DecidableEq n]

-- Every gap is a linear combination of matching products.
lemma expansion (U : unitary (Matrix n n ℂ)) (c : ℂ) (σ : Equiv.Perm n) :
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    ∃ W : Equiv.Perm n → ℂ, ∀ y, G σ y = ∑ τ, W τ * ∏ i, T y i (τ i) := by
  intro T G
  let A (τ : Equiv.Perm n) :=
    ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i, U.val i (τ i)
  refine ⟨fun τ => c * ((star U.val).det * A τ - if τ = σ then 1 else 0), ?_⟩
  intro y
  have key : (Matrix.of fun i j => U.val i j * T y i j).det =
      ∑ τ, A τ * ∏ i, T y i (τ i) := by
    rw [← det_transpose, det_apply']
    simp only [A, transpose_apply, of_apply, prod_mul_distrib, mul_assoc]
  unfold G
  rw [key, mul_comm _ (star U.val).det]
  simp only [mul_assoc, sub_mul, ite_mul, one_mul, zero_mul,
    ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]

-- A left contraction and its matched right contraction have the
-- same product of all remaining factors. This works even at zeros.
lemma paired (x : n ⊕ n → ℂ × ℂ) (τ : Equiv.Perm n) (i : n) (a b : ℂ × ℂ) :
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let P (y : n ⊕ n → ℂ × ℂ) := ∏ k, T y k (τ k)
    let L := x (.inl i)
    let R := x (.inr (τ i))
    (L.1 * a.1 + L.2 * a.2) * P (Function.update x (.inl i) b) =
      (R.1 * b.1 + R.2 * b.2) * P (Function.update x (.inr (τ i)) a) ∧
    L.1 * P (Function.update x (.inl i) (1,0)) +
      L.2 * P (Function.update x (.inl i) (0,1)) = P x := by
  intro T P L R
  let Q := ∏ k ∈ univ.erase i, T x k (τ k)
  have cut (k : n ⊕ n) (hk : k = .inl i ∨ k = .inr (τ i)) (z : ℂ × ℂ) :
      P (Function.update x k z) = T (Function.update x k z) i (τ i) * Q := by
    unfold P
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    apply prod_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    have ne' : τ j ≠ τ i := τ.injective.ne ne
    rcases hk with rfl | rfl
    · simp [T, ne]
    · simp [T, ne']
  have hx : P x = T x i (τ i) * Q := (mul_prod_erase _ _ (mem_univ i)).symm
  have hl := cut (.inl i) (Or.inl rfl)
  have hr := cut (.inr (τ i)) (Or.inr rfl)
  rw [hl, hr, hl, hl, hx]
  simp only [L, R, T, Function.update_self, Function.update_of_ne (Sum.inl_ne_inr),
    Function.update_of_ne (Sum.inr_ne_inl)]
  constructor <;> ring

-- The Euler identity and the two infinitesimal changes of basis used here
-- hold separately for each gap, with no stationarity assumption.
lemma contracts (U : unitary (Matrix n n ℂ)) (c : ℂ) (x : n ⊕ n → ℂ × ℂ)
    (σ : Equiv.Perm n) :
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    let V (k : n ⊕ n) :=
      (G σ (Function.update x k (1,0)), G σ (Function.update x k (0,1)))
    (∀ i : n, (x (.inl i)).1 * (V (.inl i)).1 + (x (.inl i)).2 * (V (.inl i)).2 =
      G σ x) ∧
    (∀ j : Bool,
      (∑ i, (x (.inl i)).1 * (if j then (V (.inl i)).2 else (V (.inl i)).1)) =
      ∑ i, (if j then (x (.inr i)).2 else (x (.inr i)).1) * (V (.inr i)).1) := by
  intro T G V
  obtain ⟨W, hw⟩ := expansion U c σ
  let P (τ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) := ∏ i, T y i (τ i)
  have he (y) : G σ y = ∑ τ, W τ * P τ y := hw y
  have bal (b : ℂ × ℂ) :
      (∑ i : n, (x (.inl i)).1 * G σ (Function.update x (.inl i) b)) =
      ∑ i : n, ((x (.inr i)).1 * b.1 + (x (.inr i)).2 * b.2) *
        G σ (Function.update x (.inr i) (1,0)) := by
    simp_rw [he, mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset n))]
    apply sum_congr rfl
    intro τ _
    refine Eq.trans ?_ (Equiv.sum_comp τ _)
    apply sum_congr rfl
    intro i _
    have hi : (x (.inl i)).1 * P τ (Function.update x (.inl i) b) =
        ((x (.inr (τ i))).1 * b.1 + (x (.inr (τ i))).2 * b.2) *
        P τ (Function.update x (.inr (τ i)) (1,0)) := by
      simpa only [mul_one, mul_zero, add_zero] using (paired x τ i (1,0) b).1
    rw [mul_left_comm, hi, mul_left_comm (W τ)]
  constructor
  · intro i
    unfold V
    dsimp only
    simp_rw [he, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro τ _
    rw [mul_left_comm, mul_left_comm (x (.inl i)).2, ← mul_add]
    exact congrArg (W τ * ·) (paired x τ i (1,0) (1,0)).2
  · intro j
    cases j
    · simpa only [V, Bool.false_eq_true, if_false, mul_one, mul_zero, add_zero]
        using bal (1,0)
    · simpa only [V, if_true, mul_zero, mul_one, zero_add] using bal (0,1)

-- Collinear left slots give a separable matrix T. Even the identity
-- permutation already has zero gap in this case.
lemma independent (U : unitary (Matrix n n ℂ)) (c : ℂ) (x : n ⊕ n → ℂ × ℂ) :
    let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    0 < (G 1 x).re →
    ∃ u v : n, (x (.inl u)).1 * (x (.inl v)).2 ≠ (x (.inl u)).2 * (x (.inl v)).1 := by
  intro T G hp
  by_contra! h
  have fac : ∃ a b : n → ℂ, ∀ i j, T x i j = a i * b j := by
    by_cases hz : ∀ i j, T x i j = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun i j => by rw [hz, zero_mul]⟩
    push Not at hz
    obtain ⟨u, v, huv⟩ := hz
    refine ⟨fun i => T x i v, fun j => T x u j / T x u v, ?_⟩
    intro i j
    rw [← mul_div_assoc]
    apply (eq_div_iff huv).2
    unfold T
    linear_combination ((x (.inr j)).1 * (x (.inr v)).2 -
      (x (.inr j)).2 * (x (.inr v)).1) * h i u
  obtain ⟨a, b, hab⟩ := fac
  have key : Matrix.of (fun i j => U.val i j * T x i j) =
      diagonal a * U.val * diagonal b := by
    ext i j
    rw [of_apply, hab, mul_diagonal, diagonal_mul]
    ring
  have hu : U.val.det * (star U.val).det = 1 := by
    have hu' : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
    rw [← det_mul, hu', det_one]
  have z : G 1 x = 0 := by
    unfold G
    rw [key, det_mul, det_mul, det_diagonal, det_diagonal]
    simp only [Equiv.Perm.one_apply, hab, prod_mul_distrib]
    linear_combination c * (∏ i, a i) * (∏ i, b i) * hu
  rw [z, Complex.zero_re] at hp
  exact lt_irrefl _ hp

end

section

variable {n : Type} [Fintype n]

-- Balance passes to the convex hull, so the two normalized families
-- have the same frame operator after conjugating the right family.
lemma frame (x : n ⊕ n → ℂ × ℂ) (d : ℝ) (hd : 0 < d)
    (s : Set (n ⊕ n → ℂ × ℂ))
    (hm : (fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)) ∈ convexHull ℝ s)
    (j : Bool)
    (hb : ∀ V ∈ s,
      (∑ i : n, (x (.inl i)).1 * (if j then (V (.inl i)).2 else (V (.inl i)).1)) =
      ∑ i : n, (if j then (x (.inr i)).2 else (x (.inr i)).1) * (V (.inr i)).1) :
    (∑ i : n, (x (.inl i)).1 *
        (if j then star (x (.inl i)).2 else star (x (.inl i)).1)) =
      ∑ i : n, (if j then (x (.inr i)).2 else (x (.inr i)).1) * star (x (.inr i)).1 := by
  let L : (n ⊕ n → ℂ × ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun V => ∑ i : n, (x (.inl i)).1 *
        (if j then (V (.inl i)).2 else (V (.inl i)).1)
      map_add' := by
        intro u v
        cases j <;> simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro r v
        cases j <;> simp [Complex.real_smul, mul_left_comm, mul_sum] }
  let R : (n ⊕ n → ℂ × ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun V => ∑ i : n, (if j then (x (.inr i)).2 else (x (.inr i)).1) *
        (V (.inr i)).1
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [Complex.real_smul, mul_left_comm, mul_sum] }
  let K := LinearMap.ker (L - R)
  have sub : s ⊆ (K : Set (n ⊕ n → ℂ × ℂ)) :=
    fun V hv => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hb V hv))
  have hk := convexHull_min sub K.convex hm
  have he := sub_eq_zero.mp (LinearMap.mem_ker.mp hk)
  apply mul_left_cancel₀ (show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne')
  cases j <;> simpa [L, R, mul_sum, mul_left_comm] using he

end

theorem main : H1 → H2 → OMA.R_DeterminantalConjecture_determinantal_conjecture_R3.H2 := by
  intro small obstruction n _ _ U c x d T G hd hx hg hm
  let V (σ : Equiv.Perm n) (i : n ⊕ n) :=
    (G σ (Function.update x i (1,0)), G σ (Function.update x i (0,1)))
  let z := fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)
  let A := {σ | (G σ x).re = d}
  have mem : z ∈ convexHull ℝ (V '' A) := by
    refine convexHull_mono ?_ hm
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  have bal (j : Bool) := frame x d hd (V '' A) mem j (by
    rintro _ ⟨σ, _, rfl⟩
    exact (contracts U c x σ).2 j)
  obtain ⟨u, v, huv⟩ := independent U c x (hd.trans_le (hg 1))
  have ne : v ≠ u := by
    rintro rfl
    exact huv (mul_comm _ _)
  let K := ((univ : Finset (n ⊕ n)).erase (.inl u)).erase (.inl v)
  have size : Fintype.card K + 2 = 2 * Fintype.card n := by
    have memv : Sum.inl v ∈ (univ : Finset (n ⊕ n)).erase (.inl u) := by
      simp [ne]
    rw [Fintype.card_coe]
    unfold K
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← add_assoc, card_erase_add_one memv,
      card_erase_add_one (mem_univ _), card_univ, Fintype.card_sum]
    omega
  let L : (n ⊕ n → ℂ × ℂ) →ₗ[ℝ] (ℝ × (K → ℂ)) :=
    { toFun := fun f =>
        (((x (.inl u)).1 * (f (.inl u)).1 + (x (.inl u)).2 * (f (.inl u)).2).im,
          fun i => star (x i).2 * (f i).1 - star (x i).1 * (f i).2)
      map_add' := by
        intro f g
        apply Prod.ext
        · simp [mul_add]; ring
        · funext i; simp [mul_add]; ring
      map_smul' := by
        intro r f
        apply Prod.ext
        · simp [Complex.real_smul, mul_left_comm, ← mul_add]
        · funext i; simp [Complex.real_smul, mul_left_comm, mul_sub] }
  have zero : L z = 0 := by
    apply Prod.ext
    · simp [L, z, Complex.mul_im]; ring
    · funext i; simp [L, z]; ring
  obtain ⟨J, inst, p, w, bound, hp, hw, hs, eq⟩ := small _ _ K A V L z mem
  rw [zero] at eq
  have im (σ : Equiv.Perm n) : (L (V σ)).1 = (G σ x).im :=
    congrArg Complex.im ((contracts U c x σ).1 u)
  have hi : ∑ j, w j * (G (p j) x).im = 0 := by
    have h := congrArg Prod.fst eq
    simpa only [Prod.fst_sum, Prod.smul_fst, im, smul_eq_mul, Prod.fst_zero] using h
  obtain ⟨i, hu, hv, hne⟩ := obstruction n U c x d u v hd hx hg huv
    (by simpa using bal false) (by simpa using bal true)
    J p w (by omega) hp hw hs hi
  let k : K := ⟨i, mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, mem_univ i⟩⟩⟩
  apply hne
  have h := congrFun (congrArg Prod.snd eq) k
  simpa only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
    Complex.real_smul, Prod.snd_zero, Pi.zero_apply, L, LinearMap.coe_mk,
    AddHom.coe_mk, k, V] using h

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1
