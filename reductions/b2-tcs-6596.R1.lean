import OMAStatements.S_b2_tcs_6596
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

-- Reduction b2-tcs-6596.R1 of Orthogonal Vectors Hypothesis
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_b2_tcs_6596_R1

open OMA.S_b2_tcs_6596
open Finset
open scoped BigOperators

/- Each row consists of t blocks of m letters. The density P of a pair
   conditioned to differ at every slot expands as a sum of products W.
   A low-order product has small variance after averaging over all pairs.
   For the other products, test against bounded functions of one row at
   a time, then sum the approximation errors.

   The two estimates below are open hypotheses. The first concerns
   finite products alone. In the second, a positive decision must be
   certified by a single pair that stays positive under arbitrary changes
   to the other rows. Only the response averaged over the locations of
   two fixed rows and over all other rows needs an approximation. -/

/-- Finite product estimates. For one block the no-agreement probability
    is p = (1 - 1/q)^m. The centered density has second moment 1/p - 1.
    For the large sets S, a route is to split each letter space into
    constants and mean-zero functions. Averaging over unequal letters
    multiplies the latter by -1/(q-1). Centering deletes the constant
    mode in every selected block. -/
def H1 : Prop :=
  ∀ h : ℕ, 8 ≤ h → ∀ b : ℕ, ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → 2 ≤ q →
    ∀ t : ℕ, 0 < t →
    let n : ℕ := 2^(h*t)
    let m := 4*h*q
    let X := Fin t → Fin m → Fin q
    let G := fun (x y : X) (i : Fin t) =>
      (if ∀ j, x i j ≠ y i j then ((q:ℝ)/(q-1:ℝ))^m else 0) - 1
    let W := fun (S : Finset (Fin t)) (x y : X) => ∏ i ∈ S, G x y i
    let D := 32*(2:ℝ)^t
    let P := fun x y => ∏ i, (1 + G x y i)
    (n:ℝ)^2 * (𝔼 x : X, 𝔼 y : X, if ∀ i j, x i j ≠ y i j then (1:ℝ) else 0) ≤ 1/12 ∧
    (𝔼 x, 𝔼 y, P x y) = 1 ∧
    ∀ S : Finset (Fin t), S.Nonempty →
      (64*S.card ≤ t →
        (∀ x, (𝔼 y, W S x y) = 0) ∧ (∀ y, (𝔼 x, W S x y) = 0) ∧
        D^2 * (𝔼 x, 𝔼 y, (W S x y)^2) ≤ (n:ℝ)^2) ∧
      (t < 64*S.card → ∀ u v : X → ℝ, (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) →
        D * (n:ℝ)^b * (𝔼 x, 𝔼 y, W S x y * (u x * v y)) ≤ 1)

/-- A structural question about rare two-row certificates on inputs
    arranged in one chosen order. The score f may overestimate the
    positive set provided its mean is at most one half. The matrices
    of conditional means may have different bounded factorizations
    for each S with a common total error budget. The case where labels
    on just the left already give a sufficiently selective cover is
    handled separately by the labels lemma below. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∃ h : ℕ, 8 ≤ h ∧ ∃ b : ℕ, ∀ Q : ℕ,
    ∃ q : ℕ, Q ≤ q ∧ 2 ≤ q ∧ ∀ a : Alg, ∀ K : ℝ, 0 < K →
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧
    let n : ℕ := 2^(h*t)
    let m := 4*h*q
    let X := Fin t → Fin m → Fin q
    let G := fun (x y : X) (i : Fin t) =>
      (if ∀ j, x i j ≠ y i j then ((q:ℝ)/(q-1:ℝ))^m else 0) - 1
    let W := fun (S : Finset (Fin t)) (x y : X) => ∏ i ∈ S, G x y i
    let c := 4*q^2
    let d := dim c n
    let Y := Fin n → X
    let Layout := Fin d ≃ Fin t × Fin m × Fin q
    Nonempty Layout → ∃ r : Layout,
    let v := fun (x : X) (k : Fin d) => decide (x (r k).1 (r k).2.1 = (r k).2.2)
    let F := fun (A B : Y) => probCorrect (wordSize a.lambda n d) a.prog true
      ⌊K*(n:ℝ)^(2-e)⌋₊ (initConfig a c n (v ∘ A) (v ∘ B))
    (∀ A B, F A B ≤ 1/3 ∨ ∃ i j : Fin n, ∀ (A' B' : Y) (i' j' : Fin n),
       A' i' = A i → B' j' = B j → 2/3 ≤ F A' B') →
    (𝔼 A, 𝔼 B, F A B) ≤ 5/12 →
    (∀ (L : X → Fin (n^b)) (J : (Fin n → Fin (n^b)) → Y → Bool),
      (∀ A B, 2/3 ≤ F A B → J (L ∘ A) B = true) →
      3/4 < 𝔼 A : Y, 𝔼 B : Y, if J (L ∘ A) B then (1:ℝ) else 0) →
    ∃ f : Y → Y → ℝ, (∀ A B, (f A B)^2 ≤ 1 ∧ (2/3 ≤ F A B → 2/3 ≤ f A B)) ∧
      (𝔼 A, 𝔼 B, f A B) ≤ 1/2 ∧
      ∃ err : Finset (Fin t) → ℝ, (∀ S, 0 ≤ err S) ∧
      (∑ S ∈ univ.powerset, err S) ≤ 1/16 ∧
      ∀ S : Finset (Fin t), t < 64*S.card →
      let M := fun x y => 𝔼 i : Fin n, 𝔼 j : Fin n, 𝔼 A, 𝔼 B,
        f (Function.update A i x) (Function.update B j y)
      ∃ u z : Fin (n^b) → X → ℝ, (∀ k x, |u k x| ≤ 1) ∧ (∀ k y, |z k y| ≤ 1) ∧
        (𝔼 x, 𝔼 y, |W S x y| * |M x y - ∑ k, u k x * z k y|) ≤ err S

variable {R : ℕ} {w : ℕ} {p : List (Instr R)} {s : Config R}

/-- A common time limit can replace the separate correctness budgets. -/
lemma stable (b : Bool) {t u : ℕ} (htu : t ≤ u)
    (h : haltsWithin w p t s = true) :
    probCorrect w p b t s = probCorrect w p b u s := by
  induction t generalizing s u with
  | zero =>
    rw [haltsWithin] at h
    cases u with
    | zero => rfl
    | succ u =>
      rw [probCorrect, probCorrect]
      cases he : p[s.pc]? with
      | none => simp [he] at h
      | some i => cases i <;> simp_all
  | succ t ih =>
    cases u with
    | zero => omega
    | succ u =>
      have hle := Nat.le_of_succ_le_succ htu
      rw [haltsWithin] at h
      rw [probCorrect, probCorrect]
      cases he : p[s.pc]? with
      | none => simp [he] at h
      | some i =>
        cases i <;> simp only [he, List.all_eq_true, List.mem_range] at h ⊢
        all_goals
          first
          | rfl
          | exact ih hle h
          | exact congrArg (· / (2 : ℝ) ^ w) (sum_congr rfl (fun v hv => ih hle (h v (mem_range.mp hv))))

lemma aligned {t u : ℕ} (b : Bool)
    (ht : haltsWithin w p t s = true) (hu : haltsWithin w p u s = true) :
    probCorrect w p b t s = probCorrect w p b u s := by
  rcases le_total t u with h|h
  · exact stable b h ht
  · exact (stable b h hu).symm

lemma common {alg : Alg} {c : ℕ} {e : ℝ} (h : Solves alg c e) :
    ∃ K : ℝ, 0 < K ∧ ∃ m : ℕ, 2 ≤ m ∧ ∀ n : ℕ, m ≤ n →
      ∀ A B : Fin n → Fin (dim c n) → Bool,
      2 / 3 ≤ probCorrect (wordSize alg.lambda n (dim c n)) alg.prog (answer A B)
        ⌊K * (n:ℝ) ^ (2-e)⌋₊ (initConfig alg c n A B) := by
  obtain ⟨hs,K,hK,m,hm,ht⟩ := h
  refine ⟨K,hK,m,hm,?_⟩
  intro n hn A B
  obtain ⟨t,hh,hc⟩ := hs n (hm.trans hn) A B
  obtain ⟨u,hu,hhu⟩ := ht n hn A B
  rw [aligned _ hh hhu, stable _ (Nat.le_floor hu) hhu] at hc
  exact hc

lemma both {w : ℕ} (p : List (Instr R)) (t : ℕ) (s : Config R) :
    probCorrect w p true t s + probCorrect w p false t s ≤ 1 := by
  induction t generalizing s with
  | zero =>
    rw [probCorrect, probCorrect]
    cases p[s.pc]? with
    | none => simp
    | some i =>
      cases i <;> simp
      rename_i b
      cases b <;> simp
  | succ t ih =>
    rw [probCorrect, probCorrect]
    cases p[s.pc]? with
    | none => simp
    | some i =>
      cases i with
      | halt b => cases b <;> simp
      | rand r =>
        simp only
        rw [← add_div, ← sum_add_distrib, div_le_iff₀ (by positivity : (0:ℝ)<2^w)]
        exact le_trans (sum_le_sum (fun v _ => ih (afterRand s r v))) (by simp)
      | _ => exact ih _

lemma cap {w : ℕ} (p : List (Instr R)) (t : ℕ) (s : Config R) :
    probCorrect w p true t s ≤ 1 := by
  induction t generalizing s with
  | zero =>
    rw [probCorrect]
    cases p[s.pc]? with
    | none => simp
    | some i =>
      cases i <;> simp
      split <;> simp
  | succ t ih =>
    rw [probCorrect]
    cases p[s.pc]? with
    | none => simp
    | some i =>
      cases i with
      | halt b => cases b <;> simp
      | rand r =>
        simp only
        rw [div_le_iff₀ (by positivity : (0:ℝ)<2^w)]
        exact le_trans (sum_le_sum (fun v _ => ih (afterRand s r v))) (by simp)
      | _ => exact ih _

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
lemma prodE (f : X × Y → ℝ) : (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ, expect_product]

/-- Exchange a fresh letter or row with a specified coordinate. -/
lemma swapE {n : ℕ} (i : Fin n) (f : X → (Fin n → X) → ℝ) :
    (𝔼 x, 𝔼 a, f x (Function.update a i x)) = 𝔼 a, f (a i) a := by
  let sw : X × (Fin n → X) → X × (Fin n → X) :=
    fun z => (z.2 i, Function.update z.2 i z.1)
  have inv : Function.Involutive sw := by
    intro z
    simp [sw]
  let e : X × (Fin n → X) ≃ X × (Fin n → X) := ⟨sw, sw, inv, inv⟩
  have eq := Fintype.expect_equiv e
    (fun z => f z.1 (Function.update z.2 i z.1))
    (fun z => f (z.2 i) z.2) (by
      intro z
      change f _ _ = f ((Function.update z.2 i z.1) i) (Function.update z.2 i z.1)
      rw [Function.update_self])
  rw [prodE, prodE] at eq
  simpa using eq

lemma rowE {n : ℕ} (i : Fin n) (f : X → ℝ) :
    (𝔼 a : Fin n → X, f (a i)) = 𝔼 x, f x := by
  simpa using (swapE i (fun x _ => f x)).symm

/-- A union bound accounts for accidental witnesses on independent lists. -/
lemma smallNo {n d : ℕ} (v : X → Fin d → Bool)
    (f : (Fin n → X) → (Fin n → X) → ℝ)
    (capf : ∀ A B, f A B ≤ 1)
    (no : ∀ A B, answer (v ∘ A) (v ∘ B) = false → f A B ≤ 1/3)
    (rare : (n : ℝ) ^ 2 * (𝔼 x, 𝔼 y,
      if ∀ j, v x j = false ∨ v y j = false then (1:ℝ) else 0) ≤ 1/12) :
    (𝔼 A, 𝔼 B, f A B) ≤ 5/12 := by
  let D := fun x y => if ∀ j, v x j = false ∨ v y j = false then (1:ℝ) else 0
  have ub (A B : Fin n → X) : f A B ≤ 1/3 + ∑ i, ∑ j, D (A i) (B j) := by
    have hp (i j) : 0 ≤ D (A i) (B j) := by unfold D; split <;> simp
    cases h : answer (v ∘ A) (v ∘ B) with
    | false => exact le_trans (no _ _ h) (le_add_of_nonneg_right
        (sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j))
    | true =>
      obtain ⟨i,j,hij⟩ := of_decide_eq_true h
      have e : D (A i) (B j) = 1 := if_pos hij
      have h1 := single_le_sum (s := univ) (f := fun j => D (A i) (B j))
        (fun j _ => hp i j) (mem_univ j)
      have h2 := single_le_sum (s := univ) (f := fun i => ∑ j, D (A i) (B j))
        (fun r _ => sum_nonneg fun j _ => hp r j) (mem_univ i)
      linarith [capf A B]
  refine le_trans (expect_le_expect (s := univ)
    (fun A _ => expect_le_expect (s := univ) (fun B _ => ub A B))) ?_
  simp only [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
  have hh (i j : Fin n) :
      (𝔼 A : Fin n → X, 𝔼 B : Fin n → X, D (A i) (B j)) = 𝔼 x, 𝔼 y, D x y := by
    simp_rw [rowE j (D _)]
    exact rowE i (fun x => 𝔼 y, D x y)
  simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold D
  linarith

/-- Reweighting by the average of W over all cross-pairs is equivalent
    to inserting two fixed rows at uniform locations and weighting by W. -/
lemma planted {n : ℕ} [NeZero n]
    (f : (Fin n → X) → (Fin n → X) → ℝ) (W : X → X → ℝ) :
    (𝔼 A : Fin n → X, 𝔼 B : Fin n → X, (𝔼 i : Fin n, 𝔼 j : Fin n, W (A i) (B j)) * f A B) =
      𝔼 x, 𝔼 y, W x y *
        (𝔼 i : Fin n, 𝔼 j : Fin n, 𝔼 A, 𝔼 B, f (Function.update A i x) (Function.update B j y)) := by
  have two (i j : Fin n) :
      (𝔼 x, 𝔼 y, W x y * (𝔼 A, 𝔼 B, f (Function.update A i x) (Function.update B j y))) =
        𝔼 A : Fin n → X, 𝔼 B : Fin n → X, W (A i) (B j) * f A B := by
    simp only [mul_expect]
    apply Eq.trans _ (swapE i (fun x A => 𝔼 B : Fin n → X, W x (B j) * f A B))
    apply expect_congr rfl
    intro x _
    rw [expect_comm]
    apply expect_congr rfl
    intro A _
    exact swapE j (fun y B => W x y * f (Function.update A i x) B)
  have reorder {U V : Type} [Fintype U] [Fintype V] (g : U → U → V → V → ℝ) :
      (𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, g a b i j) = 𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, g a b i j := by
    have inner (a : U) : (𝔼 b, 𝔼 i, 𝔼 j, g a b i j) =
        𝔼 i, 𝔼 j, 𝔼 b, g a b i j := by
      rw [expect_comm]
      exact expect_congr rfl (fun _ _ => expect_comm ..)
    simp_rw [inner]
    rw [expect_comm]
    exact expect_congr rfl (fun _ _ => expect_comm ..)
  simp only [expect_mul, mul_expect]
  rw [reorder, reorder (fun x y (i j : Fin n) =>
    𝔼 A, 𝔼 B, W x y * f (Function.update A i x) (Function.update B j y))]
  simp only [mul_expect] at two
  simp_rw [two]

lemma massDiag {n : ℕ} [NeZero n] (i : Fin n) (g h : X → ℝ) (hg : (𝔼 x, g x) = 0) :
    (𝔼 A : Fin n → X, g (A i) * (𝔼 j : Fin n, h (A j))) =
      (𝔼 x, g x * h x) / n := by
  have one (j : Fin n) :
      (𝔼 A : Fin n → X, g (A i) * h (A j)) = if i = j then 𝔼 x, g x * h x else 0 := by
    split
    · rename_i e
      subst j
      exact rowE i (fun x => g x * h x)
    · rename_i e
      rw [← swapE i (fun x A => g x * h (A j))]
      simp only [Function.update_of_ne (Ne.symm e), ← mul_expect, ← expect_mul, hg, zero_mul]
  simp_rw [mul_expect]
  rw [expect_comm]
  simp_rw [one]
  rw [Fintype.expect_eq_sum_div_card]
  simp

/-- Cross terms vanish even for two pairs with one index in common. -/
lemma squareAvg {n : ℕ} [NeZero n] (W : X → X → ℝ)
    (ha : ∀ x, (𝔼 y, W x y) = 0) (hb : ∀ y, (𝔼 x, W x y) = 0) :
    (𝔼 A : Fin n → X, 𝔼 B : Fin n → X,
      (𝔼 i : Fin n, 𝔼 j : Fin n, W (A i) (B j)) ^ 2) =
      (𝔼 x, 𝔼 y, (W x y) ^ 2) / (n:ℝ)^2 := by
  let U := fun (A : Fin n → X) (y : X) => 𝔼 i : Fin n, W (A i) y
  have aux (g : X → ℝ) (hg : (𝔼 x, g x) = 0) :
      (𝔼 A : Fin n → X, (𝔼 i : Fin n, g (A i)) ^ 2) = (𝔼 x, g x ^ 2) / n := by
    simp only [sq, expect_mul]
    rw [expect_comm]
    simp_rw [fun i : Fin n => massDiag i g g hg, Fintype.expect_const]
  have ea (A : Fin n → X) : (𝔼 y, U A y) = 0 := by
    unfold U
    rw [expect_comm]
    simp [ha]
  have es (A B : Fin n → X) :
      (𝔼 i : Fin n, 𝔼 j : Fin n, W (A i) (B j)) = 𝔼 j : Fin n, U A (B j) := expect_comm ..
  simp_rw [es, fun A => aux (U A) (ea A)]
  rw [← expect_div, expect_comm]
  unfold U
  simp_rw [fun y => aux (fun x => W x y) (hb y)]
  rw [← expect_div, expect_comm]
  ring
/-- Cauchy-Schwarz handles the small sets of blocks for every bounded score. -/
lemma lowScore {n : ℕ} [NeZero n] (D : ℝ) (hD : 0 < D) (W : X → X → ℝ)
    (hw : (∀ x, (𝔼 y, W x y) = 0) ∧ (∀ y, (𝔼 x, W x y) = 0) ∧
      D^2 * (𝔼 x, 𝔼 y, (W x y)^2) ≤ (n:ℝ)^2)
    (f : (Fin n → X) → (Fin n → X) → ℝ) (hf : ∀ A B, (f A B)^2 ≤ 1) :
    D * (𝔼 A : Fin n → X, 𝔼 B : Fin n → X,
          (𝔼 i : Fin n, 𝔼 j : Fin n, W (A i) (B j)) * f A B) ≤ 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let T := fun (A B : Fin n → X) => 𝔼 i : Fin n, 𝔼 j : Fin n, W (A i) (B j)
  have h := expect_mul_sq_le_sq_mul_sq univ
    (fun z : (Fin n → X) × (Fin n → X) => T z.1 z.2) (fun z => f z.1 z.2)
  rw [prodE, prodE, prodE] at h
  have hcap : (𝔼 A, 𝔼 B, (f A B)^2) ≤ 1 := expect_le univ_nonempty
    fun A _ => expect_le univ_nonempty fun B _ => hf A B
  have he : (𝔼 A, 𝔼 B, (T A B)^2) ≤ 1 / D^2 := by
    rw [show (𝔼 A, 𝔼 B, (T A B)^2) = _ from squareAvg (n := n) W hw.1 hw.2.1]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      simpa [mul_comm] using hw.2.2)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, one_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg D)).trans ?_
  have he' := mul_le_mul he hcap (expect_nonneg fun _ _ =>
    expect_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left he' (sq_nonneg D)).trans ?_
  exact le_of_eq (by field_simp)

omit [Nonempty X] in
/-- Pay once for the separated terms and once for the weighted residual. -/
lemma highScore {n : ℕ} [NeZero n] (b : ℕ) (D : ℝ) (hD : 0 < D)
    (W : X → X → ℝ) (M : X → X → ℝ) (E : ℝ)
    (hw : ∀ u v : X → ℝ, (∀ x, |u x| ≤ 1) → (∀ y, |v y| ≤ 1) →
        D * (n:ℝ)^b * (𝔼 x, 𝔼 y, W x y * (u x * v y)) ≤ 1)
    (hm : ∃ u z : Fin (n^b) → X → ℝ, (∀ k x, |u k x| ≤ 1) ∧ (∀ k y, |z k y| ≤ 1) ∧
      (𝔼 x, 𝔼 y, |W x y| * |M x y - ∑ k, u k x * z k y|) ≤ E) :
    D * (𝔼 x, 𝔼 y, W x y * M x y) ≤ 1 + D * E := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨u,z,hu,hz,h⟩ := hm
  let F := fun x y => ∑ k, u k x * z k y
  have ha : D * (𝔼 x, 𝔼 y, W x y * F x y) ≤ 1 := by
    have hsum := sum_le_sum (s := univ) (fun k _ => hw (u k) (z k) (hu k) (hz k))
    simp only [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow] at hsum
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^b by positivity)
    have fe : (𝔼 x, 𝔼 y, W x y * F x y) =
        ∑ k, 𝔼 x, 𝔼 y, W x y * (u k x * z k y) := by
      simp only [F, mul_sum, expect_sum_comm]
    rw [fe, ← mul_assoc, mul_comm _ D, mul_one]
    exact hsum
  have hb : D * (𝔼 x, 𝔼 y, W x y * (M x y - F x y)) ≤ D * E := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h) hD.le
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    rw [← abs_mul]
    exact le_abs_self _
  simp only [mul_sub, expect_sub_distrib] at hb
  linarith

omit [Nonempty X] in
/-- The empty set cancels the independent baseline. The remaining terms
    cost at most 1/32 in aggregate plus the error budget of 1/16. -/
lemma expand {n t : ℕ} [NeZero n] (G : X → X → Fin t → ℝ)
    (f : (Fin n → X) → (Fin n → X) → ℝ)
    (err : Finset (Fin t) → ℝ) (he : ∀ S, 0 ≤ err S)
    (he' : (∑ S ∈ univ.powerset, err S) ≤ 1/16)
    (h : ∀ S : Finset (Fin t), S.Nonempty →
      32 * (2:ℝ)^t * (𝔼 A : Fin n → X, 𝔼 B : Fin n → X,
        (𝔼 i : Fin n, 𝔼 j : Fin n, ∏ k ∈ S, G (A i) (B j) k) * f A B) ≤ 1 + 32*(2:ℝ)^t * err S) :
    (𝔼 A : Fin n → X, 𝔼 B : Fin n → X, ((𝔼 i : Fin n, 𝔼 j : Fin n,
      ∏ k, (1 + G (A i) (B j) k)) - 1) * f A B) ≤ 3/32 := by
  let U := (univ : Finset (Fin t)).powerset.erase ∅
  let W := fun (S : Finset (Fin t)) (x y : X) => ∏ k ∈ S, G x y k
  have h0 (x y : X) : (∏ k, (1 + G x y k)) = ∑ S ∈ U, W S x y + 1 := by
    rw [prod_one_add]
    have he := sum_erase_add (univ : Finset (Fin t)).powerset (fun S => W S x y)
       (show ∅ ∈ (univ : Finset (Fin t)).powerset from mem_powerset.mpr (empty_subset _))
    change (∑ S ∈ (univ : Finset (Fin t)).powerset, W S x y) = _
    rw [← he]
    simp only [U, W, prod_empty]
  have h1 := sum_le_sum (s := U) (fun S hS => h S
    (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1))
  have h2 : U.card ≤ 2^t := by
    exact le_trans (card_le_card (erase_subset _ _)) (by simp)
  have hc : (U.card:ℝ) ≤ 2^t := by exact_mod_cast h2
  have heU : (∑ S ∈ U, err S) ≤ 1/16 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => he i)).trans he'
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h1
  simp_rw [h0]
  simp only [expect_add_distrib, Fintype.expect_const, add_sub_cancel_right, expect_sum_comm, sum_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 32 * (2:ℝ)^t by positivity)
  have hmul := mul_le_mul_of_nonneg_left heU (show (0:ℝ) ≤ 32*2^t by positivity)
  exact h1.trans (by linarith)

/-- Forcing a witness raises the average score by at least 1/6. -/
lemma advantage {n d : ℕ} [NeZero n] (v : X → Fin d → Bool)
    (P : X → X → ℝ) (hp : ∀ x y, 0 ≤ P x y) (hp1 : (𝔼 x, 𝔼 y, P x y) = 1)
    (hs : ∀ x y, P x y ≠ 0 → ∀ j, v x j = false ∨ v y j = false)
    (f : (Fin n → X) → (Fin n → X) → ℝ)
    (h : ∀ A B, answer (v ∘ A) (v ∘ B) = true → 2 / 3 ≤ f A B)
    (lo : (𝔼 A, 𝔼 B, f A B) ≤ 1/2) :
    1/6 ≤ 𝔼 A : Fin n → X, 𝔼 B : Fin n → X,
      ((𝔼 i : Fin n, 𝔼 j : Fin n, P (A i) (B j)) - 1) * f A B := by
  have hg (x y : X) : P x y * (2/3) ≤ P x y *
      (𝔼 i : Fin n, 𝔼 j : Fin n, 𝔼 A, 𝔼 B,
        f (Function.update A i x) (Function.update B j y)) := by
    by_cases e : P x y = 0
    · simp [e]
    refine mul_le_mul_of_nonneg_left (le_expect univ_nonempty fun i _ =>
      le_expect univ_nonempty fun j _ => le_expect univ_nonempty fun A _ =>
        le_expect univ_nonempty fun B _ => h _ _ ?_) (hp x y)
    apply decide_eq_true
    exact ⟨i,j,by simpa using hs x y e⟩
  have hh := expect_le_expect (s := univ) (fun x _ =>
    expect_le_expect (s := univ) (fun y _ => hg x y))
  rw [← planted f P] at hh
  simp only [← expect_mul, hp1] at hh
  simp only [sub_mul, one_mul, expect_sub_distrib]
  linarith

/-- When the first list has a small label cover, conditioning a row
    on that side can change the score only through its label. This gives
    the factorization with zero error, for any test on the other list. -/
lemma labels {t n b : ℕ} [NeZero n] (F : (Fin n → X) → (Fin n → X) → ℝ)
    (W : Finset (Fin t) → X → X → ℝ) (L : X → Fin (n^b))
    (J : (Fin n → Fin (n^b)) → (Fin n → X) → Bool)
    (covers : ∀ A B, 2/3 ≤ F A B → J (L ∘ A) B = true)
    (size : (𝔼 A : Fin n → X, 𝔼 B : Fin n → X,
      if J (L ∘ A) B then (1:ℝ) else 0) ≤ 3/4) :
    let Y := Fin n → X
    ∃ f : Y → Y → ℝ, (∀ A B, (f A B)^2 ≤ 1 ∧ (2/3 ≤ F A B → 2/3 ≤ f A B)) ∧
      (𝔼 A, 𝔼 B, f A B) ≤ 1/2 ∧
      ∃ err : Finset (Fin t) → ℝ, (∀ S, 0 ≤ err S) ∧
      (∑ S ∈ univ.powerset, err S) ≤ 1/16 ∧
      ∀ S : Finset (Fin t), t < 64*S.card →
      let M := fun x y => 𝔼 i : Fin n, 𝔼 j : Fin n, 𝔼 A, 𝔼 B,
        f (Function.update A i x) (Function.update B j y)
      ∃ u z : Fin (n^b) → X → ℝ, (∀ k x, |u k x| ≤ 1) ∧ (∀ k y, |z k y| ≤ 1) ∧
        (𝔼 x, 𝔼 y, |W S x y| * |M x y - ∑ k, u k x * z k y|) ≤ err S := by
  intro Y
  let score := fun (A : Fin n → Fin (n^b)) (B : Y) =>
    (2:ℝ)/3 * (if J A B then 1 else 0)
  let f := fun (A B : Y) => score (L ∘ A) B
  refine ⟨f, ?_, ?_, fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
  · intro A B
    constructor
    · dsimp [f,score]
      split <;> norm_num
    · intro h
      simp [f,score,covers A B h]
  · dsimp [f,score]
    simp only [← mul_expect]
    linarith
  intro S _ M
  let u := fun (k : Fin (n^b)) (x : X) => if k = L x then (1:ℝ) else 0
  let z := fun (k : Fin (n^b)) (y : X) =>
    𝔼 i : Fin n, 𝔼 j : Fin n, 𝔼 A : Y, 𝔼 B : Y,
      score (Function.update (L ∘ A) i k) (Function.update B j y)
  have fact (x y : X) : M x y = ∑ k, u k x * z k y := by
    have eq (A : Y) (i : Fin n) :
        L ∘ Function.update A i x = Function.update (L ∘ A) i (L x) := by
      funext r
      by_cases e : r = i <;> simp [e]
    simp [u, ite_mul, M, f, z, eq]
    rfl
  refine ⟨u,z,?_,?_,?_⟩
  · intro k x
    unfold u
    split <;> norm_num
  · intro k y
    have h0 : 0 ≤ z k y := by
      unfold z
      refine expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
      unfold score
      split <;> norm_num
    rw [abs_of_nonneg h0]
    unfold z
    refine expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ =>
      expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => ?_
    unfold score
    split <;> norm_num
  · simp [fact]

/-- At the selected powers of two, one bit per slot and letter fits exactly. -/
lemma hasLayout {h t q : ℕ} (n : ℕ) (hn : n = 2^(h*t)) :
    let m := 4*h*q
    Nonempty (Fin (dim (4*q^2) n) ≃ Fin t × Fin m × Fin q) := by
  intro m
  have powLog : Real.logb 2 (n:ℝ) = ((h*t : ℕ) : ℝ) := by
    rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.logb, Real.log_pow]
    exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne'
  have hd : dim (4*q^2) n = Fintype.card (Fin t × Fin m × Fin q) := by
    rw [dim, powLog, ← Nat.cast_mul, Nat.ceil_natCast]
    simp only [Fintype.card_prod, Fintype.card_fin, m]
    ring
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, hd])⟩

lemma blockCode {t m q d : ℕ} (e : Fin d ≃ Fin t × Fin m × Fin q)
    (x y : Fin t → Fin m → Fin q) :
    let v := fun (x : Fin t → Fin m → Fin q) (k : Fin d) =>
      decide (x (e k).1 (e k).2.1 = (e k).2.2)
    (∀ j, v x j = false ∨ v y j = false) ↔ ∀ i j, x i j ≠ y i j := by
  intro v
  constructor
  · intro hdis i j he
    have hh := hdis (e.symm (i,j,x i j))
    simp [v,he] at hh
  · intro hdis k
    simp only [v, decide_eq_false_iff_not]
    by_cases a : x (e k).1 (e k).2.1 = (e k).2.2
    · exact Or.inr fun b => hdis _ _ (a.trans b.symm)
    · exact Or.inl a

theorem main : H1 → H2 → type_of% @OMA.S_b2_tcs_6596.main := by
  intro first second
  intro e he he'
  obtain ⟨h,hh,b,hb⟩ := second e he he'
  obtain ⟨Q,hQ⟩ := first h hh b
  obtain ⟨q,hq,hq',hram⟩ := hb Q
  let c := 4*q^2
  have hqpos : 0 < q := by omega
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro a sol
  obtain ⟨K,hK,n₀,hn₀,htime⟩ := common sol
  obtain ⟨t,ht,hlayout⟩ := hram a K hK n₀
  have ht' : 0 < t := by omega
  let n : ℕ := 2^(h*t)
  have hn : n₀ ≤ n := by
    have hmul : t ≤ h*t := by simpa using Nat.mul_le_mul_right t (show 1 ≤ h by omega)
    exact ht.trans (hmul.trans Nat.lt_two_pow_self.le)
  have hn' : 0 < n := by omega
  let : NeZero n := ⟨hn'.ne'⟩
  let : NeZero q := ⟨by omega⟩
  let m := 4*h*q
  let X := Fin t → Fin m → Fin q
  let G := fun (x y : X) (i : Fin t) =>
    (if ∀ j, x i j ≠ y i j then ((q:ℝ)/(q-1:ℝ))^m else 0) - 1
  let W := fun (S : Finset (Fin t)) (x y : X) => ∏ i ∈ S, G x y i
  let D := 32*(2:ℝ)^t
  let P := fun x y => ∏ i, (1 + G x y i)
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨hrare0,hp1,hmask⟩ := hQ q hq hq' t ht'
  obtain ⟨r,hr⟩ := hlayout (hasLayout (h := h) (t := t) (q := q) n rfl)
  let d := dim c n
  let v := fun (x : X) (k : Fin d) => decide (x (r k).1 (r k).2.1 = (r k).2.2)
  have hequiv (x y : X) : (∀ j, v x j = false ∨ v y j = false) ↔ ∀ i j, x i j ≠ y i j :=
    blockCode r x y
  have hrare : (n:ℝ)^2 * (𝔼 x : X, 𝔼 y : X,
      if ∀ j, v x j = false ∨ v y j = false then (1:ℝ) else 0) ≤ 1/12 := by
    simp_rw [hequiv]
    exact hrare0
  have hp (x y : X) : 0 ≤ P x y := by
    refine prod_nonneg fun i _ => ?_
    have hhq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    unfold G
    split
    · have : 0 ≤ ((q:ℝ)/(q-1:ℝ))^m := pow_nonneg
        (div_nonneg (by positivity) (sub_nonneg.mpr hhq)) _
      linarith
    · simp
  have hs (x y : X) (hp' : P x y ≠ 0) : ∀ j, v x j = false ∨ v y j = false := by
    apply (hequiv x y).mpr
    intro i j hxy
    apply hp'
    unfold P
    apply prod_eq_zero (mem_univ i)
    simp [G, show ¬ ∀ k, x i k ≠ y i k from fun hk => hk j hxy]
  let w := wordSize a.lambda n d
  let T := ⌊K * (n:ℝ)^(2-e)⌋₊
  let Y := Fin n → X
  let conf := fun (A B : Y) => initConfig a c n (v ∘ A) (v ∘ B)
  let F := fun A B => probCorrect w a.prog true T (conf A B)
  have no (A B : Y) (e' : answer (v ∘ A) (v ∘ B) = false) : F A B ≤ 1/3 := by
    have h' := htime n hn (v ∘ A) (v ∘ B)
    rw [e'] at h'
    have hboth : F A B + probCorrect w a.prog false T (conf A B) ≤ 1 := both _ _ _
    change 2/3 ≤ probCorrect w a.prog false T (conf A B) at h'
    linarith
  have low := smallNo v F (fun _ _ => cap _ _ _) no hrare
  have yes (A B : Y) (e' : answer (v ∘ A) (v ∘ B) = true) : 2 / 3 ≤ F A B := by
    have h' := htime n hn (v ∘ A) (v ∘ B)
    rwa [e'] at h'
  have cert (A B : Y) : F A B ≤ 1/3 ∨ ∃ i j : Fin n, ∀ (A' B' : Y) (i' j' : Fin n),
       A' i' = A i → B' j' = B j → 2/3 ≤ F A' B' := by
    cases e' : answer (v ∘ A) (v ∘ B) with
    | false => exact Or.inl (no A B e')
    | true =>
      obtain ⟨i,j,hij⟩ := of_decide_eq_true e'
      refine Or.inr ⟨i,j,?_⟩
      intro A' B' i' j' ei ej
      apply yes
      apply decide_eq_true
      exact ⟨i',j',by simpa only [Function.comp_apply, ei, ej] using hij⟩
  have pool :
    ∃ f : Y → Y → ℝ, (∀ A B, (f A B)^2 ≤ 1 ∧ (2/3 ≤ F A B → 2/3 ≤ f A B)) ∧
      (𝔼 A, 𝔼 B, f A B) ≤ 1/2 ∧
      ∃ err : Finset (Fin t) → ℝ, (∀ S, 0 ≤ err S) ∧
      (∑ S ∈ univ.powerset, err S) ≤ 1/16 ∧
      ∀ S : Finset (Fin t), t < 64*S.card →
      let M := fun x y => 𝔼 i : Fin n, 𝔼 j : Fin n, 𝔼 A, 𝔼 B,
        f (Function.update A i x) (Function.update B j y)
      ∃ u z : Fin (n^b) → X → ℝ, (∀ k x, |u k x| ≤ 1) ∧ (∀ k y, |z k y| ≤ 1) ∧
        (𝔼 x, 𝔼 y, |W S x y| * |M x y - ∑ k, u k x * z k y|) ≤ err S := by
    by_cases hnarrow : (∀ (L : X → Fin (n^b)) (J : (Fin n → Fin (n^b)) → Y → Bool),
      (∀ A B, 2/3 ≤ F A B → J (L ∘ A) B = true) →
      3/4 < 𝔼 A : Y, 𝔼 B : Y, if J (L ∘ A) B then (1:ℝ) else 0)
    · exact hr cert low hnarrow
    · push Not at hnarrow
      obtain ⟨L,J,hj,hsz⟩ := hnarrow
      exact labels F W L J hj hsz
  obtain ⟨f,hf,hfavg,err,he0,he1,hm⟩ := pool
  have hgap := advantage v P hp hp1 hs f (fun A B e' => (hf A B).2 (yes A B e')) hfavg
  have hlow : (𝔼 A : Fin n → X, 𝔼 B : Fin n → X,
      ((𝔼 i : Fin n, 𝔼 j : Fin n, P (A i) (B j)) - 1) * f A B) ≤ 3/32 := by
    apply expand G f err he0 he1
    intro S hS
    obtain ⟨hs₁,hs₂⟩ := hmask S hS
    rcases le_or_gt (64*S.card) t with hsmall|hbig
    · exact (lowScore D hd (W S) (hs₁ hsmall) f (fun A B => (hf A B).1)).trans
        (le_add_of_nonneg_right (mul_nonneg hd.le (he0 S)))
    · have le := highScore (n := n) b D hd (W S) _ (err S) (hs₂ hbig) (hm S hbig)
      rw [← planted f (W S)] at le
      exact le
  exact (by norm_num : ¬ (1:ℝ)/6 ≤ 3/32) (hgap.trans hlow)

end OMA.R_b2_tcs_6596_R1
