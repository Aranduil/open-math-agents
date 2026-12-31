import OMAStatements.S_oeis_a133158

/-!
Proof. Write BT for the binomial transform and f(k) = C(2k,k).

1. With F(n) = Sum_{k<=n} (-1)^k C(n+k,k), Pascal's rule gives
   2 F(n+1) = F(n) + (-1)^(n+1) (C(2n+2,n+1) + C(2n+1,n+1)), hence for b(n) = (-1)^n F(n):
   4 b(n+1) + 2 b(n) = 3 f(n+1).
2. BT turns a first-order relation alpha u(k+1) + beta u(k) = gamma v(k+1) + delta v(k) into
   alpha U(n+1) + (beta-alpha) U(n) = gamma V(n+1) + (delta-gamma) V(n), because
   BT g (n+1) = BT g n + BT (g(.+1)) n. Applied twice: 4 a(n+1) - 6 a(n) = 3 c(n+1) - 6 c(n),
   where c is the second binomial transform of f.
3. BT preserves a three-term recurrence with linear coefficients.
   Transform its parameters twice, then eliminate the auxiliary sequence.
-/
namespace A133158Aux
open OMA.S_oeis_a133158 Finset

theorem bt_succ (g : ℕ → ℤ) (n : ℕ) :
    binomialTransform g (n + 1) =
      binomialTransform g n + binomialTransform (fun k => g (k + 1)) n := by
  simpa [binomialTransform, Nat.add_assoc] using
    Finset.sum_choose_succ_mul (fun k _ => g k) n

theorem bt_mul (g : ℕ → ℤ) (n : ℕ) :
    binomialTransform (fun k => (k : ℤ) * g k) (n + 1) =
      ((n : ℤ) + 1) * binomialTransform (fun k => g (k + 1)) n := by
  unfold binomialTransform
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n k)
  push_cast at h ⊢
  linear_combination g (k+1)*h.symm

theorem bt_lin (g h : ℕ → ℤ) (x y : ℤ) (n : ℕ) :
    binomialTransform (fun k => x * g k + y * h k) n =
      x * binomialTransform g n + y * binomialTransform h n := by
  simp only [binomialTransform, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> refine sum_congr rfl fun _ _ => by ring

/-- Lift a first-order relation through the binomial transform. -/
theorem lift1 (u v : ℕ → ℤ) (α β γ δ : ℤ)
    (h : ∀ k, α * u (k + 1) + β * u k = γ * v (k + 1) + δ * v k) (n : ℕ) :
    α * binomialTransform u (n + 1) + (β - α) * binomialTransform u n =
      γ * binomialTransform v (n + 1) + (δ - γ) * binomialTransform v n := by
  have e := congrArg (fun F => binomialTransform F n) (funext h)
  rw [bt_lin (fun k => u (k+1)) u, bt_lin (fun k => v (k+1)) v] at e
  rw [bt_succ u, bt_succ v]
  linear_combination e

def f (k : ℕ) : ℤ := ((2 * k).choose k : ℤ)

def F (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((n + k).choose k : ℤ)

theorem F_succ (n : ℕ) :
    2 * F (n + 1) = F n + (-1) ^ (n + 1) *
      (((2 * n + 2).choose (n + 1) : ℤ) + ((2 * n + 1).choose (n + 1) : ℤ)) := by
  set S1 := ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ)
  set S2 := ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((n + 1 + k).choose (k + 1) : ℤ)
  have e1 : F (n + 1) = -S1 - S2 + 1 := by
    unfold F
    rw [sum_range_succ']
    have : ∀ k ∈ range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + 1 + (k + 1)).choose (k + 1) : ℤ) =
        -((-1 : ℤ) ^ k * ((n + 1 + k).choose k : ℤ)) -
          (-1 : ℤ) ^ k * ((n + 1 + k).choose (k + 1) : ℤ) := by
      intro k _
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, Nat.choose_succ_succ']
      push_cast; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_neg_distrib]
    simp [S1, S2]
  have e2 : F (n + 1) = S1 + (-1) ^ (n + 1) * ((2 * n + 2).choose (n + 1) : ℤ) := by
    unfold F
    rw [sum_range_succ, show n + 1 + (n + 1) = 2 * n + 2 by omega]
  have e3 : F n + (-1) ^ (n + 1) * ((2 * n + 1).choose (n + 1) : ℤ) = -S2 + 1 := by
    unfold F
    rw [show 2 * n + 1 = n + (n + 1) by omega, ← sum_range_succ
      (fun k => (-1 : ℤ) ^ k * ((n + k).choose k : ℤ)) (n + 1), sum_range_succ']
    have : ∀ k ∈ range (n + 1), (-1 : ℤ) ^ (k + 1) * ((n + (k + 1)).choose (k + 1) : ℤ) =
        -((-1 : ℤ) ^ k * ((n + 1 + k).choose (k + 1) : ℤ)) := by
      intro k _
      rw [show n + (k + 1) = n + 1 + k by omega]; ring
    rw [sum_congr rfl this, sum_neg_distrib]
    simp [S2]
  linear_combination e1 + e2 - e3

theorem b_rel (n : ℕ) : 4 * b (n + 1) + 2 * b n = 3 * f (n + 1) := by
  have hb : ∀ m, b m = (-1) ^ m * F m := fun m => rfl
  have hs : ((2 * n + 2).choose (n + 1) : ℤ) = 2 * ((2 * n + 1).choose (n + 1) : ℤ) := by
    have h1 := Nat.choose_succ_succ' (2 * n + 1) n
    have h2 := Nat.choose_symm_half n
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h1
    have : (2 * n + 2).choose (n + 1) = 2 * (2 * n + 1).choose (n + 1) := by omega
    exact_mod_cast this
  have hf : f (n + 1) = ((2 * n + 2).choose (n + 1) : ℤ) := by
    unfold f; rw [show 2 * (n + 1) = 2 * n + 2 by omega]
  rw [hb, hb, hf]
  have h := F_succ n
  have hsq : ((-1 : ℤ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hn : (-1 : ℤ) ^ n = - (-1) ^ (n + 1) := by rw [pow_succ]; ring
  rw [hn]
  linear_combination (2 * (-1 : ℤ) ^ (n + 1)) * h +
    (2 * ((2 * n + 2).choose (n + 1) : ℤ) + 2 * ((2 * n + 1).choose (n + 1) : ℤ)) * hsq - hs


theorem bt_shift (g : ℕ → ℤ) (m : ℕ) :
    binomialTransform (fun k => g (k + 1)) m = binomialTransform g (m + 1) - binomialTransform g m := by
  rw [bt_succ g m]; ring

def f1 (n : ℕ) : ℤ := binomialTransform f n
def b1 (n : ℕ) : ℤ := binomialTransform b n
def c (n : ℕ) : ℤ := binomialTransform f1 n

def law (u : ℕ → ℤ) (A B D : ℤ) := ∀ j : ℕ,
  ((j+1:ℕ):ℤ)*u (j+1) = A*((j:ℤ)*u j)+B*u j+D*((j:ℤ)*u (j-1))

theorem liftLaw {u : ℕ → ℤ} {A B D : ℤ} (h : law u A B D) :
    law (binomialTransform u) (A+2) (B+1) (D-A-1) := by
  rintro (_|n)
  · have e := h 0
    simp [binomialTransform,sum_range_succ] at e ⊢
    linear_combination e
  · have e := congrArg (fun v => binomialTransform v (n+1)) (funext h)
    let g (k : ℕ) := (k:ℤ)*u k
    let r (k : ℕ) := (k:ℤ)*u (k-1)
    have b := bt_lin (fun k => A*g k+B*u k) r 1 D (n+1)
    simp only [one_mul] at b
    rw [bt_shift g,b,bt_lin g u] at e
    dsimp only [g,r] at e
    rw [bt_mul u,bt_mul u,bt_mul (fun k => u (k-1)),bt_shift u,bt_shift u] at e
    simp only [Nat.add_sub_cancel] at e ⊢
    push_cast at e ⊢
    linear_combination e

theorem c_rel (n : ℕ) :
    ((n : ℤ) + 2) * c (n + 2) - (8 * (n : ℤ) + 12) * c (n + 1) + 12 * ((n : ℤ) + 1) * c n = 0 := by
  have h : law f 4 2 0 := by
    intro j
    have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ j)
    simp only [Nat.centralBinom_eq_two_mul_choose] at e
    unfold f
    push_cast at e ⊢
    linear_combination e
  have d := liftLaw (liftLaw h) (n+1)
  simp only [Nat.add_sub_cancel] at d
  push_cast at d
  unfold c f1
  linear_combination d

theorem a_rel (n : ℕ) : 4 * a (n + 1) - 6 * a n = 3 * c (n + 1) - 6 * c n := by
  have h1 := lift1 b f 4 2 3 0 (fun k => by linear_combination b_rel k)
  have h2 := lift1 b1 f1 4 (-2) 3 (-3) (fun k => by
    have := h1 k; unfold b1 f1; linear_combination this) n
  show 4 * binomialTransform b1 (n + 1) - 6 * binomialTransform b1 n =
    3 * binomialTransform f1 (n + 1) - 6 * binomialTransform f1 n
  linear_combination h2

end A133158Aux

open A133158Aux OMA.S_oeis_a133158 in
theorem OMA.solution : type_of% @OMA.S_oeis_a133158.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff]
  have e0 := a_rel m
  have e1 := a_rel (m + 1)
  have e2 := a_rel (m + 2)
  have g0 := c_rel m
  have g1 := c_rel (m + 1)
  push_cast at e0 e1 e2 g0 g1 ⊢
  apply mul_left_cancel₀ (a := (2:ℤ)) (by decide)
  linear_combination (12 * (m : ℤ) + 12) * e0 + (-8 * (m : ℤ) - 18) * e1 + ((m : ℤ) + 3) * e2
    - 6 * g0 + 3 * g1
