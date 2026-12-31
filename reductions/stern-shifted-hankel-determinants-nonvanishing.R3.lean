import OMAStatements.S_stern_shifted_hankel_determinants_nonvanishing

-- Credit: @minimumnz
-- Problem: Han, arXiv:2612.26228, Conjecture 5.1
-- Building on @PythonProgrammer77, R1. Attribution and source ranges below.

/-!
# Two scalar tests for the shifted Stern determinants

Write D(n) for the determinant at shift one. No conjecture on the
unshifted sequence is used. The original problem is still open.

First test (safePair). Start with b(1)=0. Read only the index:
  b(2a)   = 1 + b(a)
  b(4a+1) = b(a) + floor((a+1)/2)
  b(4a+3) = b(a+1) + floor((a+1)/2)
with each right side reduced modulo 2, for positive a in the first
two rules and nonnegative a in the last. If b(a)=1, both D(4a) and
D(4a+1) are nonzero. For example a=5,6,8,11 all qualify. The proof
uses three decimations of the moment M(X W T^j) modulo 8. The section
4j+2 includes an essential correction at j=0. The two states that
remain are evaluations of Fibonacci polynomials before and after
composition with X^2. For odd a at most one of the four orders
16a-4, 16a-3, 16a+4, 16a+5 can be singular (oddSeparation).

Second test (sieve). Put W=1+X+X^2, T=X^2 W, A(0)=0, A(1)=W,
A(a+2)=T A(a+1)+A(a), Q=X A(a)-2(1+X). The key polynomial is
R=A(a)+(X+X^2) sum_{j<a} A(j). It represents the diagonal of the
quadratic form on the radical modulo 2. At the next size use
R+X^2 A(a) instead. With M(X^i)=s(i), form the single integer

  F(a) = M(X Q^2) + 2 M(X R Q).

Then F(a) is a multiple of four, F(a)/4 mod 2 is b(a), and
D(4a)=0 requires F(a)=0 mod 16, whereas D(4a+1)=0 requires
F(a)=8 mod 16. These scalar obstructions require no kernel search.
They leave only the cases H1 and H2 below. No sufficiency for
vanishing is asserted.
-/

namespace OMA.R_stern_shifted_hankel_determinants_nonvanishing_R3
open OMA.S_stern_shifted_hankel_determinants_nonvanishing Polynomial

/- The following toolkit is by @PythonProgrammer77, Apache-2.0.
   Extracted from the indicated R1 source. Its local namespace has changed.
   The specialization of the quartet proof is identified separately below. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/stern-shifted-hankel-determinants-nonvanishing.R1.lean#L29-L987 (via LTS Wiki)

/- The moments of X^j are s(j). Write W = 1+X+X² and T = X²W.
   The tests F(0)=0, F(1)=T, F(a+2)=T F(a+1)+F(a) have
   moments V(a,j) = M(X^j F(a)). Working modulo four will give
   a triangular system with an exceptional degree in each block. -/
section Rows
variable {s : ℕ → ℤ} (se : ∀ i, s (2*i) = s i)
  (so : ∀ i, s (2*i+1) = s i + s (i+1))

include se so in
lemma three (i : ℕ) : 2 ∣ s i + s (i+1) + s (i+2) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.even_or_odd i with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [← two_mul, so, se, show 2*k+2 = 2*(k+1) by omega, se]
      omega
    · rw [so, show 2*k+1+1 = 2*(k+1) by omega, se,
        show 2*k+1+2 = 2*(k+1)+1 by omega, so]
      have hk := ih k (by omega)
      change 2 ∣ s k + s (k+1) + s (k+1) + (s (k+1) + s (k+2))
      omega

variable {V : ℕ → ℕ → ℤ} (v0 : ∀ i, V 0 i = 0)
  (v1 : ∀ i, V 1 i = s (i+2) + s (i+3) + s (i+4))
  (vr : ∀ a i, V (a+2) i =
    V (a+1) (i+2) + V (a+1) (i+3) + V (a+1) (i+4) + V a i)
include se so v0 v1 vr

lemma veven (a i : ℕ) : 2 ∣ V a i := by
  induction a using Nat.twoStepInduction generalizing i with
  | zero => rw [v0]; simp
  | one => rw [v1]; exact three se so (i+2)
  | more a h g =>
    rw [vr]
    exact dvd_add (dvd_add (dvd_add (g _) (g _)) (g _)) (h _)

set_option maxHeartbeats 800000 in
lemma jump (a i : ℕ) : 4 ∣ V (a+4) i -
    (V (a+2) (i+4) + V (a+2) (i+6) + V (a+2) (i+8) + V a i) := by
  have z := veven se so v0 v1 vr (a+2) (i+5)
  have y := veven se so v0 v1 vr (a+2) (i+6)
  have x := veven se so v0 v1 vr (a+2) (i+7)
  have w := veven se so v0 v1 vr (a+2) i
  have p := vr (a+2) i
  have q := vr (a+1) (i+2)
  have r := vr (a+1) (i+3)
  have t := vr (a+1) (i+4)
  have u := vr a i
  have l := veven se so v0 v1 vr a i
  simp only [Nat.add_assoc, Nat.reduceAdd] at p q r t u
  omega

set_option maxHeartbeats 1000000 in
lemma double_row (a : ℕ) : ∀ i,
    (4 ∣ V (2*a) (2*i) - V a i) ∧
    (4 ∣ V (2*a) (2*i+1) - (V a i + V a (i+1))) := by
  induction a using Nat.twoStepInduction with
  | zero => intro i; simp [v0]
  | one =>
    intro i
    have u := three se so (i+2)
    have v := three se so (i+3)
    have w := three se so (i+4)
    simp only [show 2*1 = 0+2 from rfl, vr, v1, v0]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    simp only [show 2*i+4 = 2*(i+2) by omega, show 2*i+5 = 2*(i+2)+1 by omega,
      show 2*i+6 = 2*(i+3) by omega, show 2*i+7 = 2*(i+3)+1 by omega,
      show 2*i+8 = 2*(i+4) by omega, show 2*i+9 = 2*(i+4)+1 by omega, so, se]
    simp only [Nat.add_assoc, Nat.reduceAdd] at u v w ⊢
    omega
  | more a h g =>
    intro i
    have p := jump se so v0 v1 vr (2*a) (2*i)
    have q := jump se so v0 v1 vr (2*a) (2*i+1)
    have z := h i
    have u := g (i+2)
    have v := g (i+3)
    have w := g (i+4)
    rw [show 2*(a+2) = 2*a+4 by omega, vr a i, vr a (i+1)]
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at u v w p q ⊢
    omega

lemma odd_even (a i : ℕ) : 4 ∣ V (2*a+1) (2*i) - 2*s (2*i) := by
  induction a with
  | zero =>
    rw [show 2*0+1 = 1 by rfl, v1,
      show 2*i+2 = 2*(i+1) by omega, show 2*i+3 = 2*(i+1)+1 by omega,
      show 2*i+4 = 2*(i+2) by omega, so, se, se, se]
    have h := three se so i
    change 4 ∣ s (i+1) + (s (i+1) + s (i+2)) + s (i+2) - 2*s i
    omega
  | succ a ih =>
    have p := vr (2*a+1) (2*i)
    have q := double_row se so v0 v1 vr (a+1) (i+1)
    have r := double_row se so v0 v1 vr (a+1) (i+2)
    have x := veven se so v0 v1 vr (a+1) (i+1)
    have y := veven se so v0 v1 vr (a+1) (i+2)
    simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at p q r ⊢
    omega

variable (s0 : s 0 = 0) (s1 : s 1 = 1)
include s0 s1
set_option maxHeartbeats 2500000 in
lemma pivot (n i : ℕ) (hi : i ≤ 4*n+1) :
    4 ∣ V n i - 2*s i - (if i = 4*n+1 then 2 else 0) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases zn : n = 0
    · subst n
      interval_cases i <;> simp [v0, s0, s1]
    rcases Nat.even_or_odd n with ⟨a,ha⟩ | ⟨a,ha⟩
    · rw [← two_mul] at ha
      subst n
      rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
      · rw [← two_mul] at hj
        subst i
        have x := ih a (by omega) j (by omega)
        have y := (double_row se so v0 v1 vr a j).1
        rw [se]
        split_ifs at x ⊢ <;> omega
      · subst i
        have x := ih a (by omega) j (by omega)
        have y := ih a (by omega) (j+1) (by omega)
        have z := (double_row se so v0 v1 vr a j).2
        rw [so]
        split_ifs at x y ⊢ <;> omega
    · subst n
      rcases Nat.even_or_odd i with ⟨j,hj⟩ | ⟨j,hj⟩
      · rw [← two_mul] at hj
        subst i
        rw [if_neg (by omega), sub_zero]
        exact odd_even se so v0 v1 vr a j
      · subst i
        cases j with
        | zero =>
          rw [if_neg (by omega), sub_zero]
          change 4 ∣ V (2*a+1) 1 - 2*s 1
          cases a with
          | zero =>
            change 4 ∣ V 1 1 - 2*s 1
            have r := so 1
            have t := se 2
            have u := so 2
            have v := se 1
            rw [v1]
            norm_num at r t u v ⊢
            omega
          | succ a =>
            have p := vr (2*a+1) 1
            have q := double_row se so v0 v1 vr (a+1) 1
            have r := double_row se so v0 v1 vr (a+1) 2
            have x := ih (2*a+1) (by omega) 1 (by omega)
            have y := ih (a+1) (by omega) 1 (by omega)
            have z := ih (a+1) (by omega) 2 (by omega)
            have w := ih (a+1) (by omega) 3 (by omega)
            have t := three se so 1
            simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at p q r x y z w t ⊢
            split_ifs at x y z w <;> omega
        | succ j =>
          have p := vr (2*a) (2*j)
          have q := (double_row se so v0 v1 vr a j).1
          have r := (double_row se so v0 v1 vr (a+1) j).1
          have x := ih a (by omega) j (by omega)
          have y : 4 ∣ V (a+1) j - 2*s j := by
            by_cases ha : a = 0
            · subst a
              have h1 := se 1
              have h2 := so 1
              have h3 := se 2
              have h4 := so 2
              have hj' : j ≤ 1 := by omega
              interval_cases j <;> rw [v1] <;> norm_num at h1 h2 h3 h4 ⊢ <;> omega
            · have e := ih (a+1) (by omega) j (by omega)
              rw [if_neg (by omega), sub_zero] at e
              exact e
          have z := odd_even se so v0 v1 vr a (j+1)
          have w := odd_even se so v0 v1 vr a (j+2)
          have t := so (j+1)
          have u := se (j+1)
          have v := se (j+2)
          simp only [Nat.mul_add, Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at p r z w t u v ⊢
          split_ifs at x ⊢ <;> omega

lemma vanishing (a i : ℕ) (hi : i ≤ 4*a) : 4 ∣ V a i - 2*s i := by
  have h := pivot se so v0 v1 vr s0 s1 a i (by omega)
  rw [if_neg (by omega), sub_zero] at h
  exact h

lemma initial (a : ℕ) : 4 ∣ V (a+1) 1 + V (a+1) 2 + V (a+1) 3 := by
  have h i (hi : i ≤ 4*(a+1)) := vanishing se so v0 v1 vr s0 s1 (a+1) i hi
  have p := h 1 (by omega)
  have q := h 2 (by omega)
  have r := h 3 (by omega)
  have t : 2 ∣ s 1 + s 2 + s 3 := three se so 1
  omega
end Rows

lemma moments (s : ℕ → ℤ) : ∃ M : ℤ[X] →ₗ[ℤ] ℤ, ∀ i : ℕ, M (X^i) = s i := by
  refine ⟨Polynomial.lsum (fun i => s i • LinearMap.id), fun i => ?_⟩
  rw [← monomial_one_right_eq_X_pow, lsum_apply, sum_monomial_index]
  · simp
  · simp

lemma family (W T : ℤ[X]) : ∃ A : ℕ → ℤ[X],
    A 0 = 0 ∧ A 1 = W ∧ ∀ a, A (a+2) = T*A (a+1)+A a := by
  exact ⟨Nat.twoStepInduction (motive := fun _ => ℤ[X]) 0 W
    (fun _ P Q => T*Q+P), rfl, rfl, fun _ => rfl⟩

lemma twice (M : ℤ[X] →ₗ[ℤ] ℤ) (P : ℤ[X]) : M (2*P) = 2*M P := by
  rw [two_mul, map_add, two_mul]

section Tests
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
  (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
  (s0 : s 0 = 0) (s1 : s 1 = 1) (hm : ∀ i : ℕ, M (X^i) = s i)
  {W T : ℤ[X]} (hw : W = 1 + X + X^2) (ht : T = X^2 * W)
  {A : ℕ → ℤ[X]} (a0 : A 0 = 0) (a1 : A 1 = W)
  (ar : ∀ a, A (a+2) = T*A (a+1) + A a)
  {Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))

include hw ht a0 a1 ar in
lemma degree_A (a : ℕ) :
    (A a).natDegree ≤ 4*a-2 ∧ (0 < a → (A a).Monic ∧ (A a).natDegree = 4*a-2) := by
  have dw : W.Monic ∧ W.natDegree = 2 := by
    rw [hw, add_comm]
    have h : (1 + X : ℤ[X]).natDegree < (X^2 : ℤ[X]).natDegree := by
      have u := natDegree_add_le (1 : ℤ[X]) X
      simp at u ⊢
      omega
    exact ⟨(monic_X_pow 2).add_of_left (degree_lt_degree h),
      (natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow 2)⟩
  have dt : T.Monic ∧ T.natDegree = 4 := by
    rw [ht]
    exact ⟨(monic_X_pow 2).mul dw.1, by
      rw [natDegree_mul (monic_X_pow 2).ne_zero dw.1.ne_zero, dw.2, natDegree_X_pow]⟩
  induction a using Nat.twoStepInduction with
  | zero => simp [a0]
  | one => simp [a1, dw.1, dw.2]
  | more a g h =>
    obtain ⟨m, e⟩ := h.2 (by omega)
    have u : (T * A (a+1)).natDegree = 4*(a+2)-2 := by
      rw [natDegree_mul dt.1.ne_zero m.ne_zero, dt.2, e]; omega
    have t : (A a).natDegree < (T * A (a+1)).natDegree := by omega
    rw [ar, natDegree_add_eq_left_of_natDegree_lt t, u]
    exact ⟨le_rfl, fun _ => ⟨(dt.1.mul m).add_of_left (degree_lt_degree t), rfl⟩⟩

include hw ht a0 a1 ar hq in
lemma degree_Q (a : ℕ) (ha : 0 < a) : (Q a).Monic ∧ (Q a).natDegree = 4*a-1 := by
  obtain ⟨m,e⟩ := (degree_A hw ht a0 a1 ar a).2 ha
  have h : (X * A a).natDegree = 4*a-1 := by
    rw [mul_comm, natDegree_mul_X m.ne_zero, e]; omega
  have t : (2*(1+X) : ℤ[X]).natDegree < (X * A a).natDegree := by
    have y := natDegree_add_le (1 : ℤ[X]) X
    have z := natDegree_mul_le (p := (2 : ℤ[X])) (q := 1+X)
    simp at y z
    omega
  rw [hq, natDegree_sub_eq_left_of_natDegree_lt t, h]
  exact ⟨(monic_X.mul m).sub_of_left (degree_lt_degree t), rfl⟩

include se so s0 s1 hm hw ht a0 a1 ar hq in
set_option maxHeartbeats 1500000 in
lemma test_values :
    (∀ a j, j ≤ 4*a+1 →
      4 ∣ M (X^(j+1)*Q a) - (if j = 4*a+1 then 2 else 0)) ∧
    (∀ a, 4 ∣ M (X * A a)) := by
  let V : ℕ → ℕ → ℤ := fun a i => M (X^(i+2)*A a)
  have v0 : ∀ i, V 0 i = 0 := by simp [V,a0]
  have v1 : ∀ i, V 1 i = s (i+2) + s (i+3) + s (i+4) := by
    intro i
    dsimp [V]
    rw [a1, hw, show (X : ℤ[X])^(i+2)*(1+X+X^2) = X^(i+2)+X^(i+3)+X^(i+4) by ring,
      map_add, map_add, hm, hm, hm]
  have vr : ∀ a i, V (a+2) i =
      V (a+1) (i+2) + V (a+1) (i+3) + V (a+1) (i+4) + V a i := by
    intro a i
    dsimp [V]
    rw [ar, ht, hw, show X^(i+2) * (X^2*(1+X+X^2) * A (a+1)+A a) =
      X^(i+2+2)*A (a+1) + X^(i+3+2)*A (a+1) + X^(i+4+2)*A (a+1) + X^(i+2)*A a by ring,
      map_add, map_add, map_add]
  constructor
  · intro a j hj
    have p := pivot se so v0 v1 vr s0 s1 a j hj
    have r := three se so j
    dsimp [V] at p
    rw [hq, show X^(j+1)*(X*A a - 2*(1+X)) =
      X^(j+2)*A a - 2*(X^(j+1)+X^(j+2)) by ring, map_sub, twice, map_add, hm, hm]
    omega
  · intro a
    induction a using Nat.twoStepInduction with
    | zero => simp [a0]
    | one =>
      rw [a1, hw, show (X : ℤ[X])*(1+X+X^2) = X^1+X^2+X^3 by ring,
        map_add, map_add, hm, hm, hm]
      have u : s 2 = s 1 := se 1
      have v : s 3 = s 1 + s 2 := so 1
      omega
    | more a g _ =>
      have y := initial se so v0 v1 vr s0 s1 a
      dsimp [V] at y
      rw [ar, ht, hw, show X*(X^2*(1+X+X^2)*A (a+1)+A a) =
        X^(1+2)*A (a+1) + X^(2+2)*A (a+1) + X^(3+2)*A (a+1) + X*A a by ring,
        map_add, map_add, map_add]
      exact dvd_add y g
end Tests

/- Every degree d in the matrix has a detecting row modulo four,
except possibly d = 4a-1 when the size is 4a or 4a+1. -/
set_option maxHeartbeats 1800000 in
lemma detectors {M : ℤ[X] →ₗ[ℤ] ℤ} (m1 : M X = 1)
    {A Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))
    (da : ∀ a, (A a).natDegree ≤ 4*a-2)
    (dq : ∀ a, 0 < a → (Q a).Monic ∧ (Q a).natDegree = 4*a-1)
    (test : ∀ a j, j ≤ 4*a+1 →
      4 ∣ M (X^(j+1)*Q a) - (if j = 4*a+1 then 2 else 0))
    (extra : ∀ a, 4 ∣ M (X * A a))
    {n d : ℕ} (hd : d < n) (hn : 2 ≤ n)
    (good : ∀ a, d+1 = 4*a → 4*a+2 ≤ n) :
    ∃ P : ℤ[X], P.natDegree < n ∧ ∀ j ≤ d,
      4 ∣ M (X^(j+1)*P) - (if j = d then 2 else 0) := by
  by_cases hd0 : d = 0
  · subst d
    refine ⟨2, by simp; omega, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [pow_one, mul_comm, twice, m1]
    norm_num
  by_cases h2 : d % 4 = 2
  · let a := d/4
    have e : d = 4*a+2 := by unfold a; omega
    refine ⟨A (a+1) - A a, ?_, ?_⟩
    · have p := da (a+1)
      have q := da a
      have r := natDegree_sub_le (A (a+1)) (A a)
      omega
    intro j hj
    cases j with
    | zero =>
      rw [pow_one, mul_sub, map_sub, if_neg (by omega), sub_zero]
      exact dvd_sub (extra _) (extra _)
    | succ j =>
      have p := test (a+1) j (by omega)
      have q := test a j (by omega)
      have r : X^(j+1+1)*(A (a+1)-A a) = X^(j+1)*Q (a+1) - X^(j+1)*Q a := by
        rw [hq,hq]; ring
      rw [r, map_sub]
      split_ifs at p q ⊢ <;> omega
  let a := (d+2)/4
  have ba : d ≤ 4*a+1 ∧ 4*a ≤ d+1 := by unfold a; omega
  let b := 4*a+1-d
  have eb : d + b = 4*a+1 := by unfold b; omega
  refine ⟨X^b * Q a, ?_, ?_⟩
  · have t := natDegree_mul_le (p := (X : ℤ[X])^b) (q := Q a)
    rw [natDegree_X_pow] at t
    by_cases u : a = 0
    · have g := da 0
      have k := natDegree_add_le (1 : ℤ[X]) X
      have l := natDegree_mul_le (p := (2 : ℤ[X])) (q := 1+X)
      have m := natDegree_mul_le (p := X) (q := A 0)
      have r := natDegree_sub_le (X*A 0) (2*(1+X))
      rw [← hq] at r
      rw [u] at t ⊢
      simp at k l m
      omega
    · have k := (dq a (by omega)).2
      by_cases z : d+1 = 4*a
      · have := good a z
        omega
      omega
  · intro j hj
    have h := test a (j+b) (by omega)
    rw [← mul_assoc, ← pow_add, show j+1+b = j+b+1 by omega]
    split_ifs at h ⊢ <;> omega

lemma dot_expand (M : ℤ[X] →ₗ[ℤ] ℤ) (P R : ℤ[X]) :
    M (X*P*R) = ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * M (X^(i+1)*R) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show X*(C (P.coeff i)*X^i)*R = C (P.coeff i)*(X^(i+1)*R) by ring, C_mul', map_smul]
  rfl

lemma dot_dvd {M : ℤ[X] →ₗ[ℤ] ℤ} {P R : ℤ[X]} {n : ℕ} {k : ℤ}
    (hp : P.natDegree < n) (hr : ∀ j < n, k ∣ M (X^(j+1)*R)) :
    k ∣ M (X*P*R) := by
  rw [dot_expand]
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact dvd_mul_of_dvd_right (hr i (by omega)) _

lemma cycles {M : ℤ[X] →ₗ[ℤ] ℤ} {s : ℕ → ℤ}
    (hm : ∀ i : ℕ, M (X^i) = s i)
    (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    {R : ℤ[X]} (h1 : 2 ∣ M (X^(0+1)*R)) (h2 : 2 ∣ M (X^(1+1)*R)) (i : ℕ) :
    2 ∣ M (X^(i+1)*R) := by
  induction i using Nat.twoStepInduction with
  | zero => exact h1
  | one => exact h2
  | more i h g =>
    let P : ℤ[X] := X^i+X^(i+1)+X^(i+2)
    have e : 2 ∣ M (X*R*P) := by
      apply dot_dvd (n := R.natDegree+1) (by omega)
      intro j _
      rw [show X^(j+1) * P = X^(j+1+i) + X^(j+1+i+1) + X^(j+1+i+2) by unfold P; ring,
        map_add, map_add, hm, hm, hm]
      exact he _
    rw [show X*R*P = X^(i+1)*R + X^(i+1+1)*R + X^(i+2+1)*R by unfold P; ring,
      map_add, map_add] at e
    omega

lemma detect_leading {M : ℤ[X] →ₗ[ℤ] ℤ} {s : ℕ → ℤ}
    (hm : ∀ i : ℕ, M (X^i) = s i) (s1 : s 1 = 1)
    (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    {n d : ℕ} {P R : ℤ[X]} (hk : ∀ j < n, 4 ∣ M (X^(j+1)*P))
    (hd : ¬ 2 ∣ P.coeff d) (hd' : ∀ i, d < i → 2 ∣ P.coeff i)
    (hr : R.natDegree < n)
    (det : ∀ j ≤ d, 4 ∣ M (X^(j+1)*R) - (if j = d then 2 else 0)) : False := by
  have nz : P.coeff d ≠ 0 := fun h => hd (by simp [h])
  have hdeg : d ≤ P.natDegree := le_of_not_gt fun h => nz (coeff_eq_zero_of_natDegree_lt h)
  have mem : d ∈ Finset.range (P.natDegree+1) := Finset.mem_range.mpr (by omega)
  by_cases zd : d = 0
  · subst d
    have e := hk 0 (by omega)
    rw [show (X : ℤ[X])^(0+1)*P = X*P*1 by ring, dot_expand,
      ← Finset.add_sum_erase _ _ mem] at e
    have y : 2 ∣ ∑ i ∈ (Finset.range (P.natDegree+1)).erase 0,
        P.coeff i * M (X^(i+1)*1) := by
      apply Finset.dvd_sum
      intro i hi
      have t := (Finset.mem_erase.mp hi).1
      exact dvd_mul_of_dvd_left (hd' i (by omega)) _
    rw [mul_one, hm, s1, mul_one] at e
    omega
  have er (j : ℕ) (hj : j ≤ d) : 2 ∣ M (X^(j+1)*R) := by
    have u := det j hj
    split_ifs at u <;> omega
  have ee := cycles hm he (er 0 (by omega)) (er 1 (by omega))
  have e := dot_dvd hr hk
  rw [mul_right_comm, dot_expand, ← Finset.add_sum_erase _ _ mem] at e
  have y : 4 ∣ ∑ i ∈ (Finset.range (P.natDegree+1)).erase d,
        P.coeff i * M (X^(i+1)*R) := by
    apply Finset.dvd_sum
    intro i hi
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with h|h
    · have u := det i h.le
      rw [if_neg h.ne, sub_zero] at u
      exact dvd_mul_of_dvd_right u _
    exact mul_dvd_mul (hd' i h) (ee i)
  have r := det d le_rfl
  rw [if_pos rfl] at r
  have t := dvd_mul_of_dvd_right r (P.coeff d)
  rw [mul_sub] at t
  omega

lemma halve {P : ℤ[X]} (h : ∀ j, 2 ∣ P.coeff j) :
    ∃ B : ℤ[X], P = 2*B ∧ B.natDegree ≤ P.natDegree := by
  choose b hb using h
  refine ⟨∑ j ∈ Finset.range (P.natDegree+1), C (b j)*X^j, ?_, ?_⟩
  · conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hb, C_mul, map_ofNat, mul_assoc]
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma primitive {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (hm : ∀ i : ℕ, M (X^i) = s i) {n : ℕ} (hn : 0 < n)
    (h : (Matrix.of fun i j : Fin n => s (i.val + j.val + 1)).det = 0) :
    ∃ P : ℤ[X], P.natDegree < n ∧ (∀ j < n, M (X^(j+1)*P) = 0) ∧
      ∃ d, ¬ 2 ∣ P.coeff d := by
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
  let F : ℕ → Prop := fun b => 0 < b ∧ ∃ P : ℤ[X], P.natDegree < n ∧
    (∀ j < n, M (X^(j+1)*P) = 0) ∧ (P.coeff k.val).natAbs = b
  have ex : ∃ b, F b := by
    let P : ℤ[X] := ∑ j : Fin n, C (v j)*X^j.val
    refine ⟨(v k).natAbs, Int.natAbs_pos.mpr hk, P, ?_, ?_, ?_⟩
    · suffices P.natDegree ≤ n-1 by omega
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · intro i hi
      have e := congrFun he (⟨i,hi⟩ : Fin n)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at e
      unfold P
      rw [Finset.mul_sum, map_sum, ← e]
      apply Finset.sum_congr rfl
      intro j _
      rw [show (X : ℤ[X])^(i+1)*(C (v j)*X^j.val) = C (v j)*X^(i+j.val+1) by ring,
        C_mul', map_smul, hm]
      exact mul_comm _ _
    · simp [P, ← Fin.ext_iff]
  classical
  obtain ⟨hb,P,hp,hd,heq⟩ := Nat.find_spec ex
  refine ⟨P,hp,hd,?_⟩
  by_contra! hall
  obtain ⟨B,hb',hdeg⟩ := halve hall
  rw [hb', two_mul, coeff_add, ← two_mul, Int.natAbs_mul] at heq
  norm_num at heq
  have lt : (B.coeff k.val).natAbs < Nat.find ex := by omega
  apply Nat.find_min ex lt
  refine ⟨by omega, B, by omega, ?_, rfl⟩
  intro j hj
  have y := hd j hj
  rw [hb', mul_left_comm, twice] at y
  omega

lemma highest {P : ℤ[X]} (h : ∃ i, ¬ 2 ∣ P.coeff i) :
    ∃ d ≤ P.natDegree, (¬ 2 ∣ P.coeff d) ∧ (∀ j, d < j → 2 ∣ P.coeff j) := by
  let S := (Finset.range (P.natDegree+1)).filter (fun i => ¬ 2 ∣ P.coeff i)
  have mem (i : ℕ) (hi : ¬ 2 ∣ P.coeff i) : i ∈ S := by
    have u : i ≤ P.natDegree := le_of_not_gt fun e => hi (by rw [coeff_eq_zero_of_natDegree_lt e]; simp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
  obtain ⟨i,hi⟩ := h
  have ne : S.Nonempty := ⟨i,mem i hi⟩
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp (S.max'_mem ne)
  refine ⟨S.max' ne,Nat.le_of_lt_succ (Finset.mem_range.mp hd), hd', fun j hj => ?_⟩
  by_contra he
  exact (not_le_of_gt hj) (Finset.le_max' _ j (mem j he))

section Rank
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ} (hm : ∀ i : ℕ, M (X^i) = s i)
    (s1 : s 1 = 1) (he : ∀ i, 2 ∣ s i + s (i+1) + s (i+2))
    (detect : ∀ n d : ℕ, d < n → 2 ≤ n → (∀ a, d+1 = 4*a → 4*a+2 ≤ n) →
      ∃ R : ℤ[X], R.natDegree < n ∧ ∀ j ≤ d,
        4 ∣ M (X^(j+1)*R) - (if j = d then 2 else 0))
include hm s1 he detect

lemma exceptional {n : ℕ} (hn : 2 ≤ n) {P : ℤ[X]} (hp : P.natDegree < n)
    (h : ∀ j < n, 4 ∣ M (X^(j+1)*P)) (odd : ∃ i, ¬ 2 ∣ P.coeff i) :
    ∃ a, 0 < a ∧ 4*a ≤ n ∧ n ≤ 4*a+1 ∧ ¬ 2 ∣ P.coeff (4*a-1) := by
  obtain ⟨d, hd, ho, ht⟩ := highest odd
  by_cases g : ∀ a, d+1 = 4*a → 4*a+2 ≤ n
  · obtain ⟨R,hr,det⟩ := detect n d (by omega) hn g
    exact False.elim (detect_leading hm s1 he h ho ht hr det)
  push Not at g
  obtain ⟨a, e, y⟩ := g
  exact ⟨a,by omega,by omega,by omega,by rwa [show 4*a-1 = d by omega]⟩

/- At two consecutive exceptional sizes, the same monic polynomial R
   can be used to test for a characteristic-zero kernel. -/
lemma compare_forms {a n : ℕ} (ha : 0 < a) (lo : 4*a ≤ n) (hi : n ≤ 4*a+1)
    {R : ℤ[X]} (hr : R.Monic) (dr : R.natDegree = 4*a-1)
    (ker : ∀ j < n, 4 ∣ M (X^(j+1)*R))
    {P : ℤ[X]} (hp : P.natDegree < n) (kp : ∀ j < n, 4 ∣ M (X^(j+1)*P))
    (odd : ∃ i, ¬ 2 ∣ P.coeff i) :
    (∀ i, 2 ∣ (P-R).coeff i) ∧ 8 ∣ M (X*R*R) - M (X*P*P) := by
  obtain ⟨b,hb,bl,bu,ob⟩ := exceptional hm s1 he detect (by omega) hp kp odd
  have e : b = a := by omega
  subst b
  have d : (P-R).natDegree < n := lt_of_le_of_lt (natDegree_sub_le P R) (by omega)
  have even : ∀ i, 2 ∣ (P-R).coeff i := by
    by_contra! ho
    have k (j : ℕ) (hj : j < n) : 4 ∣ M (X^(j+1)*(P-R)) := by
      rw [mul_sub, map_sub]
      exact dvd_sub (kp j hj) (ker j hj)
    obtain ⟨c,hc,cl,cu,oc⟩ := exceptional hm s1 he detect (by omega) d k ho
    have e : c = a := by omega
    subst c
    rw [coeff_sub, show R.coeff (4*a-1) = 1 by rw [← dr, coeff_natDegree]; exact hr] at oc
    omega
  refine ⟨even,?_⟩
  obtain ⟨B,eq,db⟩ := halve even
  have x := dot_dvd (show B.natDegree < n by omega) kp
  have y := dot_dvd (show B.natDegree < n by omega) ker
  have r : X*R*R = X*P*P - 2*(X*B*P + X*B*R) := by
    linear_combination -(X*P + X*R) * eq
  rw [r, map_sub, twice, map_add]
  omega

end Rank

lemma scaleM (M : ℤ[X] →ₗ[ℤ] ℤ) (z : ℤ) (p : ℤ[X]) : M (C z * p) = z*M p := by
  rw [C_mul', map_smul]; rfl

section Decimation
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)

include se so hm in
lemma decimate (P : ℤ[X]) :
    M (P.comp (X^2)) = M P ∧ M (X*P.comp (X^2)) = M ((1+X)*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => simp only [add_comp, mul_add, map_add, h.1, k.1, h.2, k.2, and_self]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]
    constructor
    · rw [scaleM, scaleM, hm, hm, se]
    · rw [mul_left_comm, mul_left_comm (1+X), scaleM, scaleM,
        show (X : ℤ[X])*X^(2*n) = X^(2*n+1) by ring,
        show (1+X : ℤ[X])*X^n = X^n + X^(n+1) by ring,
        map_add, hm, hm, hm, so]

include se so hm hw in
lemma W_even (P : ℤ[X]) : 2 ∣ M (W*P) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => rw [mul_add, map_add]; exact dvd_add h k
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, scaleM, hw,
      show (1+X+X^2 : ℤ[X])*X^n = X^n + X^(n+1)+X^(n+2) by ring,
      map_add, map_add, hm, hm, hm]
    exact dvd_mul_of_dvd_right (three se so n) _

include se so hm hw in
lemma W_parts (P : ℤ[X]) :
    M (W*P.comp (X^2)) = 2*M ((1+X)*P) ∧
    M (X*W*P.comp (X^2)) = M (W*P) + 2*M (X*P) := by
  have h := decimate se so hm P
  have k := decimate se so hm (X*P)
  rw [mul_comp, X_comp] at k
  constructor
  · rw [hw, show (1+X+X^2)*P.comp (X^2) =
      P.comp (X^2) + X*P.comp (X^2) + X^2*P.comp (X^2) by ring,
      map_add, map_add, k.1, h.1, h.2, add_mul, one_mul, map_add]
    ring
  · rw [hw, show X*(1+X+X^2)*P.comp (X^2) =
      X*P.comp (X^2) + X^2*P.comp (X^2) + X*(X^2*P.comp (X^2)) by ring,
      map_add, map_add, k.2, k.1, h.2,
      show (1+X+X^2)*P = (1+X)*P + ((1+X)*(X*P) - X*P) by ring, map_add, map_sub]
    ring

include hw in
lemma W_square : W^2 = W.comp (X^2) + 2*X*W := by
  rw [hw]
  simp only [add_comp, one_comp, pow_comp, X_comp]; ring

include hw ht in
lemma T_square : T^2 = T.comp (X^2) + 2*X^5*W := by
  rw [ht, mul_pow, W_square hw, mul_comp, pow_comp, X_comp]; ring

include hw ht in
lemma T_expansion (n : ℕ) : ∃ B : ℤ[X],
    T^(2*n) = (T^n).comp (X^2) +
      2*X^5*W*(C (n : ℤ)*(T^(n-1)).comp (X^2)) + 2*(2*(W*B)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B*T^2 + X^10*W*C (n : ℤ)*(T^(n-1)).comp (X^2), ?_⟩
    rw [Nat.mul_succ, pow_add, h, T_square hw ht, Nat.add_sub_cancel,
      pow_succ T n, mul_comp, Nat.cast_succ, map_add, map_one]
    have p : C (n : ℤ)*(T^(n-1)).comp (X^2)*T.comp (X^2) =
        C (n : ℤ)*(T^n).comp (X^2) := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, pow_succ T n, mul_comp, mul_assoc]
    linear_combination 2*X^5*W * p
end Decimation

/- A second lift. On the subring generated by T the moments have
   particularly simple residues modulo eight. -/
section Lift
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
include se so hm hw ht

lemma positive_power (n : ℕ) (hn : 0 < n) (P : ℤ[X]) :
    2 ∣ M (P*T^n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, ht, show P*((X^2*W)^m*(X^2*W)) = W*(P*(X^2*W)^m*X^2) by ring]
  exact W_even se so hm hw _

lemma expansion_M (n : ℕ) (P : ℤ[X]) :
    8 ∣ M (P*T^(2*n)) - M (P*(T^n).comp (X^2)) -
        2*(n:ℤ)*M (P*X^5*W*(T^(n-1)).comp (X^2)) := by
  obtain ⟨B,h⟩ := T_expansion hw ht n
  have y := W_even se so hm hw (P*B)
  rw [h, show P*((T^n).comp (X^2)+2*X^5*W*(C (n:ℤ)*(T^(n-1)).comp (X^2))+2*(2*(W*B))) =
     P*(T^n).comp (X^2)+2*(C (n:ℤ)*(P*X^5*W*(T^(n-1)).comp (X^2)))+2*(2*(W*(P*B))) by ring,
     map_add, map_add, twice, scaleM, twice, twice]
  obtain ⟨b, hb⟩ := y
  exact ⟨b, by rw [hb]; ring⟩

lemma half_M (n : ℕ) (P : ℤ[X]) :
    4 ∣ M (P*T^(2*n)) - M (P*(T^n).comp (X^2)) := by
  have u := expansion_M se so hm hw ht n P
  have r := W_even se so hm hw (P*X^5*(T^(n-1)).comp (X^2))
  rw [show W*(P*X^5*(T^(n-1)).comp (X^2)) = P*X^5*W*(T^(n-1)).comp (X^2) by ring] at r
  have v := mul_dvd_mul (show (2 : ℤ) ∣ 2*(n:ℤ) by simp) r
  omega

lemma odd_parts (P : ℤ[X]) :
    M (T*P.comp (X^2)) = 2*M ((X+X^2)*P) ∧
    (4 ∣ M (W*T*P.comp (X^2)) - M (X*W*P)) ∧
    (4 ∣ M (X*W*T*P.comp (X^2)) - (M (X*W*P) + M (T*P))) := by
  constructor
  · have h := (W_parts se so hm hw (X*P)).1
    rw [mul_comp, X_comp, show W*(X^2 * P.comp (X^2)) = T*P.comp (X^2) by rw [ht]; ring,
      show (1+X)*(X*P) = (X+X^2)*P by ring] at h
    exact h
  have k := decimate se so hm (X*W*P)
  simp only [mul_comp, X_comp] at k
  have h : W*T*P.comp (X^2) = X^2*W.comp (X^2)*P.comp (X^2) +
      2*(W*(X^3*P.comp (X^2))) := by
    rw [ht, show W*(X^2*W) = X^2*W^2 by ring, W_square hw]; ring
  constructor
  · rw [h, map_add, twice, k.1]
    have := W_even se so hm hw (X^3*P.comp (X^2))
    omega
  · rw [show X*W*T*P.comp (X^2) = X*(W*T*P.comp (X^2)) by ring, h,
      mul_add, show X*(2*(W*(X^3*P.comp (X^2)))) = 2*(W*(X^4*P.comp (X^2))) by ring,
      map_add, twice, k.2, show (1+X)*(X*W*P) = X*W*P + T*P by rw [ht]; ring, map_add]
    have := W_even se so hm hw (X^4*P.comp (X^2))
    omega

variable (s0 : s 0 = 0) (s1 : s 1 = 1)
include s0 s1
set_option maxHeartbeats 1200000 in
lemma pow_four (n : ℕ) : (4 ∣ M (T^n)) ∧ (4 ∣ M (X*W*T^n)) ∧
    (0 < n → 4 ∣ M (W*T^n)) := by
  have m0 : M 1 = 0 := by simpa [s0] using hm 0
  have m1 : M X = 1 := by simpa [s1] using hm 1
  have m2 : M (X^2) = 1 := by rw [hm, show s 2 = s 1 from se 1,s1]
  have m3 : M (X^3) = 2 := by
    rw [hm, show s 3 = s 1 + s 2 from so 1, show s 2 = s 1 from se 1,s1]; norm_num
  have x0 : M (X*W) = 4 := by
    rw [hw, show (X : ℤ[X])*(1+X+X^2) = X + X^2 + X^3 by ring, map_add, map_add, m1, m2, m3]
    norm_num
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n; simp [m0,x0]
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [← two_mul] at hk
      subst n
      obtain ⟨a,b,c⟩ := ih k (by omega)
      have d := c (by omega)
      have x := half_M se so hm hw ht k 1
      have y := half_M se so hm hw ht k (X*W)
      have w := half_M se so hm hw ht k W
      rw [one_mul, one_mul, (decimate se so hm _).1] at x
      rw [(W_parts se so hm hw _).2] at y
      rw [(W_parts se so hm hw _).1] at w
      have r := positive_power se so hm hw ht k (by omega) X
      have t := positive_power se so hm hw ht k (by omega) (1+X)
      omega
    · subst n
      obtain ⟨a,b,c⟩ := ih k (by omega)
      have x := half_M se so hm hw ht k T
      have y := half_M se so hm hw ht k (X*W*T)
      have w := half_M se so hm hw ht k (W*T)
      obtain ⟨r,t,u⟩ := odd_parts se so hm hw ht (T^k)
      rw [r] at x
      have p : 2 ∣ M ((X+X^2)*T^k) := by
        by_cases g : k = 0
        · rw [g,pow_zero,mul_one,map_add,m1,m2]; norm_num
        exact positive_power se so hm hw ht k (by omega) _
      have e : 4 ∣ M (T^(2*k+1)) := by rw [pow_succ']; omega
      have f : 4 ∣ M (T*T^k) := by
        rw [← pow_succ']
        by_cases g : k = 0
        · exact (show k+1 = 2*k+1 by omega).symm ▸ e
        exact (ih (k+1) (by omega)).1
      rw [pow_succ', ← mul_assoc (X*W), ← mul_assoc W]
      rw [pow_succ'] at e
      omega

lemma double_power (n : ℕ) : 8 ∣ M (T^(2*n)) - M (T^n) := by
  cases n with
  | zero => simp
  | succ n =>
    have e := expansion_M se so hm hw ht (n+1) 1
    simp only [one_mul, Nat.add_sub_cancel, (decimate se so hm _).1] at e
    have p := (W_parts se so hm hw (X^2*T^n)).2
    rw [mul_comp, pow_comp, X_comp, show X*W*((X^2)^2*(T^n).comp (X^2)) =
          X^5*W*(T^n).comp (X^2) by ring,
        show W*(X^2*T^n) = T^(n+1) by rw [pow_succ, ht]; ring,
        show X*(X^2*T^n) = X^3*T^n by ring] at p
    have h := (pow_four se so hm hw ht s0 s1 (n+1)).1
    have f : 2 ∣ M (X^3*T^n) := by
      by_cases z : n = 0
      · rw [z,pow_zero,mul_one,hm, show s 3 = s 1 + s 2 from so 1,
          show s 2 = s 1 from se 1,s1]
        norm_num
      exact positive_power se so hm hw ht n (by omega) _
    have g : 4 ∣ M (X^5*W*(T^n).comp (X^2)) := by omega
    have d := mul_dvd_mul (show (2:ℤ) ∣ 2*((n+1:ℕ):ℤ) by simp) g
    omega

lemma odd_power (n : ℕ) (hn : 0 < n) : 8 ∣ M (T^(2*n+1)) := by
  have e := expansion_M se so hm hw ht n T
  have p := (odd_parts se so hm hw ht (X^2*T^(n-1))).2.2
  have ht' : T^n = T*T^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [mul_comp, pow_comp, X_comp, show X*W*T*((X^2)^2*(T^(n-1)).comp (X^2)) =
        T*X^5*W*(T^(n-1)).comp (X^2) by ring, ← map_add,
      show X*W*(X^2*T^(n-1)) + T*(X^2*T^(n-1)) = (X+X^2)*T^n by
        conv_rhs => rw [ht']
        rw [ht]; ring] at p
  have h := pow_four se so hm hw ht s0 s1 n
  have f := h.2.2 hn
  rw [show W*T^n = T^n+(X+X^2)*T^n by rw [hw]; ring, map_add] at f
  have g : 4 ∣ M (T*X^5*W*(T^(n-1)).comp (X^2)) := by omega
  have d := mul_dvd_mul (show (2:ℤ) ∣ 2*(n:ℤ) by simp) g
  rw [(odd_parts se so hm hw ht _).1] at e
  rw [pow_succ']
  omega
end Lift

section Subring
variable {M : ℤ[X] →ₗ[ℤ] ℤ} {T : ℤ[X]}
    (four : ∀ n : ℕ, 4 ∣ M (T^n))
    (dou : ∀ n : ℕ, 8 ∣ M (T^(2*n)) - M (T^n))
    (odd : ∀ n : ℕ, 0 < n → 8 ∣ M (T^(2*n+1)))
    (mt : M T = 4)

include four in
lemma sub_four (P : ℤ[X]) : 4 ∣ M (P.comp T) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g => rw [add_comp, map_add]; exact dvd_add h g
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, scaleM]
    exact dvd_mul_of_dvd_right (four n) _

lemma consecutive (z : ℤ) : 2 ∣ z^2 - z := by
  rcases Int.even_or_odd z with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨2*k^2-k, by ring⟩
  · exact ⟨2*k^2+k, by ring⟩

include four dou odd mt in
lemma square_rules (P : ℤ[X]) :
    (8 ∣ M ((P.comp T)^2) - M (P.comp T)) ∧
    (8 ∣ M (T*(P.comp T)^2) - 4*P.coeff 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q h g =>
    have r := sub_four four (P*Q)
    have u := sub_four four (X*P*Q)
    rw [mul_comp] at r
    rw [mul_comp, mul_comp, X_comp] at u
    rw [add_comp, coeff_add, add_sq, show 2*P.comp T*Q.comp T = 2*(P.comp T*Q.comp T) by ring,
        mul_add T, mul_add T,
        show T*(2*(P.comp T*Q.comp T)) = 2*(T*P.comp T*Q.comp T) by ring]
    simp only [map_add, twice]
    omega
  | monomial n a =>
    have y := mul_dvd_mul (consecutive a) (four n)
    have z := dvd_mul_of_dvd_right (dou n) (a^2)
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
        mul_pow, ← map_pow, ← pow_mul, Nat.mul_comm n 2,
        mul_left_comm T, ← pow_succ', scaleM, scaleM, scaleM,
        coeff_C_mul_X_pow]
    constructor
    · rw [mul_sub] at z
      rw [sub_mul] at y
      omega
    · split_ifs with q
      · subst n
        simp only [mul_zero, zero_add, pow_one, mt]
        have := consecutive a
        omega
      · have e := dvd_mul_of_dvd_right (odd n (by omega)) (a^2)
        simpa using e

variable {U : ℕ → ℤ[X]} (u0 : U 0 = 0) (u1 : U 1 = 1)
  (ur : ∀ n, U (n+2) = X*U (n+1) + U n)
include u0 u1 ur

lemma U_double (a : ℕ) :
    U (2*a+1) = U (a+1)^2 + U a^2 ∧
    U (2*(a+1)) = X*U (a+1)^2 + 2*(U (a+1)*U a) := by
  induction a with
  | zero =>
    change U 1 = U 1 ^ 2 + U 0 ^ 2 ∧ U (0+2) = X*U 1^2 + 2*(U 1*U 0)
    rw [ur,u0,u1]; constructor <;> ring
  | succ a ih =>
    have e : U (2*(a+1)+1) = U (a+1+1)^2 + U (a+1)^2 := by
      rw [show 2*(a+1)+1 = 2*a+1+2 by omega, ur (2*a+1),
        show 2*a+1+1 = 2*(a+1) by omega, ih.2, ih.1, ur a]
      ring
    refine ⟨e,?_⟩
    rw [show 2*(a+1+1) = 2*(a+1)+2 by omega, ur (2*(a+1)), e, ih.2, ur a]
    ring

lemma U_constant (a : ℕ) : (U (a+1)).coeff 0 + (U a).coeff 0 = 1 := by
  induction a with
  | zero => simp [u0,u1]
  | succ a h => rw [ur, coeff_add, coeff_X_mul_zero, zero_add, add_comm]; exact h

include four dou odd mt in
lemma norm_U (a : ℕ) (ha : 0 < a) : 8 ∣ M ((T*(U a).comp T)^2) - 4 := by
  have k := square_rules four dou odd mt (X*U a)
  rw [mul_comp, X_comp] at k
  suffices g : 8 ∣ M (T*(U a).comp T) - 4 by omega
  clear k
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases Nat.even_or_odd a with ⟨b,e⟩ | ⟨b,e⟩
    · rw [← two_mul] at e
      subst a
      obtain ⟨j,rfl⟩ : ∃ j, b = j+1 := ⟨b-1,by omega⟩
      have w := ih (j+1) (by omega) (by omega)
      have y := sub_four four (X*(U (j+1)*U j))
      rw [mul_comp, X_comp] at y
      rw [(U_double u0 u1 ur j).2, add_comp, mul_comp, X_comp, pow_comp, mul_comp,
          show (2 : ℤ[X]).comp T = 2 by norm_num,
          show T*(T*((U (j+1)).comp T)^2 + 2*(U (j+1)*U j).comp T) =
            (T*(U (j+1)).comp T)^2 + 2*(T*(U (j+1)*U j).comp T) by ring, map_add, twice]
      have m := (square_rules four dou odd mt (X*U (j+1))).1
      rw [mul_comp, X_comp] at m
      omega
    · subst a
      have y := (square_rules four dou odd mt (U (b+1))).2
      have z := (square_rules four dou odd mt (U b)).2
      have c := U_constant u0 u1 ur b
      rw [(U_double u0 u1 ur b).1, add_comp, pow_comp, pow_comp, mul_add, map_add]
      omega
end Subring

section Doubling
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
include se so hm

lemma doubled_kernel {a : ℕ} {R : ℤ[X]} (ker : ∀ j ≤ 4*a, 4 ∣ M (X^(j+1)*R)) :
    ∀ j ≤ 4*(2*a), 4 ∣ M (X^(j+1)*(X*R.comp (X^2))) := by
  intro j hj
  rcases Nat.even_or_odd j with ⟨i,h⟩ | ⟨i,h⟩
  · rw [← two_mul] at h
    subst j
    have p := (decimate se so hm (X^(i+1)*R)).1
    rw [mul_comp, pow_comp, X_comp] at p
    rw [show X^(2*i+1)*(X*R.comp (X^2)) = (X^2)^(i+1)*R.comp (X^2) by ring, p]
    exact ker _ (by omega)
  · subst j
    have p := (decimate se so hm (X^(i+1)*R)).2
    rw [mul_comp, pow_comp, X_comp] at p
    rw [show X^(2*i+1+1)*(X*R.comp (X^2)) = X*((X^2)^(i+1)*R.comp (X^2)) by ring, p,
        show (1+X)*(X^(i+1)*R) = X^(i+1)*R + X^(i+1+1)*R by ring, map_add]
    exact dvd_add (ker _ (by omega)) (ker _ (by omega))

lemma doubled_form (R : ℤ[X]) :
    M (X*(X*R.comp (X^2))*(X*R.comp (X^2))) = M (X*R*R) + M ((X*R)^2) := by
  have h := (decimate se so hm (X*R*R)).2
  rw [mul_comp,mul_comp,X_comp] at h
  rw [show X*(X*R.comp (X^2))*(X*R.comp (X^2)) =
    X*(X^2*R.comp (X^2)*R.comp (X^2)) by ring, h,
    show (1+X)*(X*R*R) = X*R*R+(X*R)^2 by ring, map_add]

lemma shifted_square {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2*W)
    {F R : ℤ[X]} (r : X*R = T*F - 2*(X+X^2))
    (g : 8 ∣ M ((T*F)^2) - 4) : 8 ∣ M ((X*R)^2) - 4 := by
  have x := W_even se so hm hw (X^2*F*(X+X^2))
  rw [show W*(X^2*F*(X+X^2)) = T*F*(X+X^2) by rw [ht]; ring] at x
  have y : 2 ∣ M ((X+X^2)^2) := by
    rw [show ((X:ℤ[X])+X^2)^2 = X^2+2*X^3+X^4 by ring, map_add, map_add, twice,
      hm, hm, hm, show s 4 = s 2 from se 2]
    omega
  rw [r, show (T*F-2*(X+X^2))^2 =
    (T*F)^2 + 2*(2*((X+X^2)^2 - T*F*(X+X^2))) by ring, map_add, twice, twice, map_sub]
  omega
end Doubling

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/stern-shifted-hankel-determinants-nonvanishing.R1.lean#L1199-L1247 (via LTS Wiki)
lemma stern_e (i : ℕ) : (stern (2*i) : ℤ) = stern i := by
  cases i with
  | zero => rfl
  | succ k =>
    rw [show 2*(k+1) = 2*k+2 by omega, stern, if_pos (by omega),
      show (2*k+2)/2 = k+1 by omega]

lemma stern_o (i : ℕ) : (stern (2*i+1) : ℤ) = (stern i : ℤ) + stern (i+1) := by
  cases i with
  | zero => simp [stern]
  | succ k =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, stern, if_neg (by omega),
      show (2*k+1+2)/2 = k+1 by omega,Nat.cast_add]

section Filter
variable {M : ℤ[X] →ₗ[ℤ] ℤ} (hm : ∀ i : ℕ, M (X^i) = (stern i : ℤ))
    {K : ℕ → Prop}
    (hk : ∀ n, K n ↔ ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ j < n, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i)
include hm hk

lemma necessary {n : ℕ} (hn : 0 < n)
    (h : (Matrix.of fun i j : Fin n => (stern (i.val+j.val+1) : ℤ)).det = 0) :
    K n := by
  obtain ⟨P,hp,g,o⟩ := primitive hm hn h
  exact (hk _).mpr ⟨P,hp,fun j hj => by simp [g j hj],o⟩

lemma size_four : K 4 := by
  let P : ℤ[X] := X^3 + X^2 - X - 2
  have d : P.natDegree < 4 := by
    have u := natDegree_add_le ((X:ℤ[X])^3) (X^2)
    have v := natDegree_sub_le ((X:ℤ[X])^3+X^2) X
    have w := natDegree_sub_le ((X:ℤ[X])^3+X^2-X) 2
    simp only [natDegree_X_pow, natDegree_X, natDegree_ofNat] at u v w
    unfold P; omega
  refine (hk 4).mpr ⟨P,d,?_,3,?_⟩
  · intro j hj
    rw [show X^(j+1)*P = X^(j+4)+X^(j+3)-X^(j+2)-2*X^(j+1) by unfold P; ring,
      map_sub,map_sub,map_add,twice,hm,hm,hm,hm]
    have h1 : (stern 1 : ℤ) = 1 := by simp [stern]
    have h2 := stern_e 1
    have h3 := stern_o 1
    have h4 := stern_e 2
    have h5 := stern_o 2
    have h6 := stern_e 3
    have h7 := stern_o 3
    norm_num at h2 h3 h4 h5 h6 h7
    interval_cases j <;> norm_num <;> omega
  · norm_num [P,coeff_X_pow,coeff_X]
end Filter

/- New digit calculation by @minimumnz.
The four identities below separate the first-order correction in
T^(2n). Only two even-power moments of W need a correction modulo 8. -/

section Sections
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)

include se so hm hw

lemma sqEven (P : ℤ[X]) :
    M (W^2*P.comp (X^2)) = 3*M (W*P) + 4*M (X*P) := by
  rw [W_square hw, add_mul, ← mul_comp,
    show 2*X*W*P.comp (X^2) = 2*(X*W*P.comp (X^2)) by ring,
    map_add, twice, (decimate se so hm _).1, (W_parts se so hm hw _).2]
  ring

lemma sqOdd (P : ℤ[X]) :
    M (X*W^2*P.comp (X^2)) =
    M ((1+X)*(W*P)) + 4*M ((1+X)*(X*P)) := by
  have e : X*W^2*P.comp (X^2) = X*(W*P).comp (X^2) + 2*(W*(X*P).comp (X^2)) := by
    rw [W_square hw, mul_comp, mul_comp, X_comp]; ring
  rw [e, map_add, twice, (decimate se so hm _).2, (W_parts se so hm hw _).1]
  ring

lemma cubeEven (P : ℤ[X]) :
    4 ∣ M (W^3*P.comp (X^2)) := by
  have e : W^3*P.comp (X^2) = W*(W*P).comp (X^2) + 2*(X*W^2*P.comp (X^2)) := by
    rw [mul_comp, show W.comp (X^2) = W^2 - 2*X*W from eq_sub_of_add_eq (W_square hw).symm]
    ring
  rw [e, map_add, twice, (W_parts se so hm hw _).1, sqOdd se so hm hw]
  omega

lemma cubeOdd (P : ℤ[X]) :
    4 ∣ M (X*W^3*P.comp (X^2)) - M (W*(W*P)) := by
  have e : X*W^3*P.comp (X^2) =
      X*W*(W*P).comp (X^2) + 2*(W^2*(X*P).comp (X^2)) := by
    rw [mul_comp, mul_comp, X_comp,
      show W.comp (X^2) = W^2 - 2*X*W from eq_sub_of_add_eq (W_square hw).symm]
    ring
  rw [e, map_add, twice, (W_parts se so hm hw _).2, sqEven se so hm hw, mul_left_comm X W]
  omega

end Sections
section Weighted
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)

include se so hm hw ht
lemma hEven (n : ℕ) (hn : 0 < n) :
    8 ∣ M (X*W*T^(2*n)) - (M (W*T^n) + 2*M (X*T^n)) - 2*(n:ℤ)*M (X*T^n) := by
  have ex := expansion_M se so hm hw ht n (X*W)
  rw [(W_parts se so hm hw _).2] at ex
  have q := sqEven se so hm hw (X^3*T^(n-1))
  rw [mul_comp, pow_comp, X_comp,
    show W^2*((X^2)^3*(T^(n-1)).comp (X^2)) = X*W*X^5*W*(T^(n-1)).comp (X^2) by ring,
    show W*(X^3*T^(n-1)) = X*T^n by
      conv_rhs => rw [show T^n = T*T^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
      rw [ht]; ring] at q
  have x := positive_power se so hm hw ht n hn X
  have y : 4 ∣ M (X*W*X^5*W*(T^(n-1)).comp (X^2)) - M (X*T^n) := by omega
  have u := mul_dvd_mul (show (2 : ℤ) ∣ 2*(n:ℤ) by simp) y
  rw [mul_sub] at u
  omega

lemma hOdd (n : ℕ) :
    8 ∣ M (X*W*T^(2*n+1)) - (M (X*W*T^n) + M (T^(n+1))) -
      4*M ((X^2+X^3)*T^n) := by
  have ex := expansion_M se so hm hw ht n (X*W*T)
  have c := cubeEven se so hm hw (X^4*T^(n-1))
  rw [mul_comp, pow_comp, X_comp, show W^3*((X^2)^4*(T^(n-1)).comp (X^2)) =
    X*W*T*X^5*W*(T^(n-1)).comp (X^2) by rw [ht]; ring] at c
  have u := mul_dvd_mul (show (2 : ℤ) ∣ 2*(n:ℤ) by simp) c
  have q := sqOdd se so hm hw (X*T^n)
  rw [mul_comp, X_comp, show X*W^2*(X^2*(T^n).comp (X^2)) = X*W*T*(T^n).comp (X^2) by
      rw [ht]; ring,
    show (1+X)*(W*(X*T^n)) = X*W*T^n + T^(n+1) by rw [pow_succ,ht]; ring,
    show (1+X)*(X*(X*T^n)) = (X^2+X^3)*T^n by ring, map_add] at q
  rw [pow_succ', ← mul_assoc]
  omega
end Weighted

section ScalarParts
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
    (s0 : s 0 = 0) (s1 : s 1 = 1)
include se so hm hw ht s0 s1

lemma wEven (n : ℕ) (hn : 0 < n) :
    8 ∣ M (W*T^(2*n)) - 2*M (X*T^n) - 2*(n:ℤ)*M (X*T^n) := by
  have ex := expansion_M se so hm hw ht n W
  rw [(W_parts se so hm hw _).1, add_mul, one_mul, map_add] at ex
  have q := sqOdd se so hm hw (X^2*T^(n-1))
  rw [mul_comp, pow_comp, X_comp,
    show X*W^2*((X^2)^2*(T^(n-1)).comp (X^2)) = W*X^5*W*(T^(n-1)).comp (X^2) by ring,
    show W*(X^2*T^(n-1)) = T^n by
      conv_rhs => rw [show T^n = T*T^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
      rw [ht]; ring, add_mul, one_mul, map_add] at q
  have t := (pow_four se so hm hw ht s0 s1 n).1
  have y : 4 ∣ M (W*X^5*W*(T^(n-1)).comp (X^2)) - M (X*T^n) := by omega
  have u := mul_dvd_mul (show (2 : ℤ) ∣ 2*(n:ℤ) by simp) y
  rw [mul_sub] at u
  omega

lemma wOdd (n : ℕ) (hn : 0 < n) :
    8 ∣ M (W*T^(2*n+1)) - M (X*W*T^n) := by
  have ex := expansion_M se so hm hw ht n (W*T)
  have c := cubeOdd se so hm hw (X^3*T^(n-1))
  rw [mul_comp, pow_comp, X_comp,
    show X*W^3*((X^2)^3*(T^(n-1)).comp (X^2)) = W*T*X^5*W*(T^(n-1)).comp (X^2) by
      rw [ht]; ring,
    show W*(W*(X^3*T^(n-1))) = X*W*T^n by
      conv_rhs => rw [show T^n = T*T^(n-1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
      rw [ht]; ring] at c
  have h := (pow_four se so hm hw ht s0 s1 n).2.1
  have y : 4 ∣ M (W*T*X^5*W*(T^(n-1)).comp (X^2)) := by omega
  have u := mul_dvd_mul (show (2 : ℤ) ∣ 2*(n:ℤ) by simp) y
  have q := sqEven se so hm hw (X*T^n)
  rw [mul_comp, X_comp, show W^2*(X^2*(T^n).comp (X^2)) = W*T*(T^n).comp (X^2) by
      rw [ht]; ring,
    show W*(X*T^n) = X*W*T^n by ring,
    show X*(X*T^n) = X^2*T^n by ring] at q
  have p := positive_power se so hm hw ht n hn (X^2)
  rw [pow_succ', ← mul_assoc]
  omega

lemma jEven (n : ℕ) :
    4 ∣ M (X*T^(2*n)) - M (X*T^n) := by
  have e := half_M se so hm hw ht n X
  rw [(decimate se so hm _).2, add_mul, one_mul, map_add] at e
  have := (pow_four se so hm hw ht s0 s1 n).1
  omega

lemma jOdd (n : ℕ) (hn : 0 < n) : 4 ∣ M (X*T^(2*n+1)) := by
  have e := half_M se so hm hw ht n (X*T)
  have q := (W_parts se so hm hw (X*T^n)).2
  rw [mul_comp, X_comp,
    show X*W*(X^2*(T^n).comp (X^2)) = X*T*(T^n).comp (X^2) by rw [ht]; ring,
    show W*(X*T^n) = X*W*T^n by ring, show X*(X*T^n) = X^2*T^n by ring] at q
  have t := (pow_four se so hm hw ht s0 s1 n).2.1
  have p := positive_power se so hm hw ht n hn (X^2)
  rw [pow_succ', ← mul_assoc]
  omega

end ScalarParts

section ThreeSections
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
    (s0 : s 0 = 0) (s1 : s 1 = 1)
include se so hm hw ht s0 s1

omit s0 in
lemma baseMoments :
    M (X*W) = 4 ∧ M T = 4 ∧ M (X*T) = 6 ∧ M (W*T) = 16 ∧
    M (X*(1+X)^2) = 5 ∧ M ((X^2+X^3)*1) = 3 := by
  have m1 : M X = 1 := by simpa [s1] using hm 1
  have m2 : M (X^2) = 1 := by rw [hm, show s 2 = s 1 from se 1,s1]
  have m3 : M (X^3) = 2 := by
    rw [hm, show s 3 = s 1 + s 2 from so 1, show s 2 = s 1 from se 1,s1]
    norm_num
  have m4 : M (X^4) = 1 := by rw [hm, show s 4 = s 2 from se 2, show s 2 = s 1 from se 1,s1]
  have m5 : M (X^5) = 3 := by
    rw [hm, show s 5 = s 2 + s 3 from so 2, show s 3 = s 1 + s 2 from so 1,
      show s 2 = s 1 from se 1,s1]
    norm_num
  have h : M (X*W) = 4 := by
    rw [hw,show (X:ℤ[X])*(1+X+X^2) = X+X^2+X^3 by ring, map_add,map_add,m1,m2,m3]
    norm_num
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · rw [ht,hw,show (X:ℤ[X])^2*(1+X+X^2) = X^2+X^3+X^4 by ring,
      map_add,map_add,m2,m3,m4]
    norm_num
  · rw [ht,hw,show X*((X:ℤ[X])^2*(1+X+X^2)) = X^3+X^4+X^5 by ring,
      map_add,map_add,m3,m4,m5]
    norm_num
  · have q := sqEven se so hm hw X
    rw [X_comp, show W^2*X^2 = W*T by rw [ht]; ring, mul_comm W X, h, ← sq, m2] at q
    omega
  · rw [show (X:ℤ[X])*(1+X)^2 = X+2*X^2+X^3 by ring,
      map_add,map_add,twice,m1,m2,m3]
    norm_num
  · rw [mul_one, map_add,m2,m3]; norm_num

lemma hEvenOdd (n : ℕ) (hn : 0 < n) :
    8 ∣ M (X*W*T^(4*n+2)) - M (X*W*T^n) := by
  have e := hEven se so hm hw ht (2*n+1) (by omega)
  have w := wOdd se so hm hw ht s0 s1 n hn
  have j := jOdd se so hm hw ht s0 s1 n hn
  have prod := mul_dvd_mul (show (2:ℤ) ∣ 2*((2*n+1:ℕ):ℤ) by simp) j
  rw [show 4*n+2 = 2*(2*n+1) by omega]
  omega

lemma hOddEven (n : ℕ) :
    8 ∣ M (X*W*T^(4*n+1)) - M (X*W*T^(2*n)) := by
  have h := hOdd se so hm hw ht (2*n)
  rw [show 4*n+1 = 2*(2*n)+1 by omega]
  by_cases z : n = 0
  · subst n
    obtain ⟨_,m,_,_,_,r⟩ := baseMoments se so hm hw ht s1
    norm_num only [mul_zero, zero_add, pow_zero, pow_one, m, r] at h ⊢
    omega
  have q := odd_power se so hm hw ht s0 s1 n (by omega)
  have p := positive_power se so hm hw ht (2*n) (by omega) (X^2+X^3)
  omega

lemma hFour (n : ℕ) (hn : 0 < n) :
    8 ∣ M (X*W*T^(4*n)) - 2*(n:ℤ)*M (X*T^n) := by
  have e := hEven se so hm hw ht (2*n) (by omega)
  have w := wEven se so hm hw ht s0 s1 n hn
  have j := jEven se so hm hw ht s0 s1 n
  have p := positive_power se so hm hw ht (2*n) (by omega) X
  have prod := mul_dvd_mul (show (4:ℤ) ∣ 2*((2*n:ℕ):ℤ) by omega) p
  rw [show 4*n = 2*(2*n) by omega]
  omega

lemma sections :
    (∀ n : ℕ, 8 ∣ M (X*W*T^(4*n)) -
      (if n = 0 then 4 else if n = 1 then 4 else 0)) ∧
    (∀ n : ℕ, 8 ∣ M (X*W*T^(4*n+1)) - M (X*W*T^(2*n))) ∧
    (∀ n : ℕ, 8 ∣ M (X*W*T^(4*n+2)) - M (X*W*T^n) - (if n = 0 then 4 else 0)) := by
  obtain ⟨h,_,x,w,_⟩ := baseMoments se so hm hw ht s1
  refine ⟨?_, hOddEven se so hm hw ht s0 s1, ?_⟩
  · intro n
    by_cases z : n = 0
    · subst n; simp [h]
    have e := hFour se so hm hw ht s0 s1 n (by omega)
    by_cases u : n = 1
    · subst n
      rw [pow_one, x, Nat.cast_one] at e
      rw [if_neg z, if_pos rfl]
      omega
    rw [if_neg z, if_neg u]
    rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
    · have p := positive_power se so hm hw ht n (by omega) X
      have q := mul_dvd_mul (show (4:ℤ) ∣ 2*(n:ℤ) by omega) p
      omega
    · have p := jOdd se so hm hw ht s0 s1 k (by omega)
      rw [← hk] at p
      have q := mul_dvd_mul (show (2:ℤ) ∣ 2*(n:ℤ) by simp) p
      omega
  · intro n
    by_cases z : n = 0
    · subst n
      have e := hEven se so hm hw ht 1 (by decide)
      rw [Nat.mul_one, pow_one, x, w, Nat.cast_one] at e
      rw [mul_zero, zero_add, pow_zero, mul_one, h, if_pos rfl]
      omega
    rw [if_neg z, sub_zero]
    exact hEvenOdd se so hm hw ht s0 s1 n (by omega)

end ThreeSections

section Linear
variable {H : ℤ[X] →ₗ[ℤ] ℤ} (four : ∀ P, 4 ∣ H P)

/-- Pull the weight XW back along T. -/
lemma pullback (M : ℤ[X] →ₗ[ℤ] ℤ) (W T : ℤ[X])
    (div4 : ∀ n : ℕ, 4 ∣ M (X*W*T^n)) :
    ∃ H : ℤ[X] →ₗ[ℤ] ℤ, (∀ P, H P = M (X*W*P.comp T)) ∧ (∀ P, 4 ∣ H P) := by
  obtain ⟨H,h⟩ := moments (fun n => M (X*W*T^n))
  refine ⟨H,?_,?_⟩
  · intro P
    induction P using Polynomial.induction_on' with
    | add P Q p q => rw [add_comp, mul_add, map_add, map_add, p, q]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
        mul_left_comm (X*W), scaleM, scaleM, h]
  · intro P
    induction P using Polynomial.induction_on' with
    | add P Q p q => rw [map_add]; exact dvd_add p q
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, scaleM, h]
      exact dvd_mul_of_dvd_right (div4 n) _

include four in
lemma frobenius (A P Z : ℤ[X]) :
    8 ∣ H (A*(P.comp Z)^2) - H (A*P.comp (Z^2)) := by
  induction P using Polynomial.induction_on' with
  | add P Q p q =>
    have y := four (A*(P.comp Z*Q.comp Z))
    rw [add_comp, add_comp, add_sq, mul_add, mul_add, mul_add,
      show A*(2*P.comp Z*Q.comp Z) = 2*(A*(P.comp Z*Q.comp Z)) by ring]
    simp only [map_add, twice]
    omega
  | monomial n a =>
    have v := mul_dvd_mul (consecutive a) (four (A*(Z^2)^n))
    rw [sub_mul] at v
    rw [← C_mul_X_pow_eq_monomial, mul_comp, mul_comp, C_comp, C_comp, pow_comp,
      pow_comp, X_comp, X_comp, mul_pow, ← map_pow, show (Z^n)^2 = (Z^2)^n by ring,
      mul_left_comm A, mul_left_comm A (C a), scaleM, scaleM]
    exact v

variable
  (r0 : ∀ n : ℕ, 8 ∣ H (X^(4*n)) - (if n = 0 then 4 else if n = 1 then 4 else 0))
  (r1 : ∀ n : ℕ, 8 ∣ H (X^(4*n+1)) - H (X^(2*n)))
  (r2 : ∀ n : ℕ, 8 ∣ H (X^(4*n+2)) - H (X^n) - (if n = 0 then 4 else 0))

include r0 in
lemma sectionZero (P : ℤ[X]) :
    8 ∣ H (P.comp (X^4)) - 4*(P.coeff 0 + P.coeff 1) := by
  induction P using Polynomial.induction_on' with
  | add P Q p q => rw [add_comp, map_add, coeff_add, coeff_add]; omega
  | monomial n a =>
    have v := dvd_mul_of_dvd_right (r0 n) a
    rw [mul_sub] at v
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      scaleM, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases z : n = 0
    · subst n; norm_num at v ⊢; omega
    by_cases o : n = 1
    · subst n; norm_num at v ⊢; omega
    simp [z,o,Ne.symm z, Ne.symm o] at v ⊢
    exact v

include r1 in
lemma sectionOne (P : ℤ[X]) :
    8 ∣ H (X*P.comp (X^4)) - H (P.comp (X^2)) := by
  induction P using Polynomial.induction_on' with
  | add P Q p q => rw [add_comp, add_comp, mul_add, map_add, map_add]; omega
  | monomial n a =>
    have v := dvd_mul_of_dvd_right (r1 n) a
    rw [mul_sub] at v
    rw [← C_mul_X_pow_eq_monomial, mul_comp, mul_comp, C_comp, C_comp, pow_comp,
      pow_comp, X_comp, X_comp, ← pow_mul, ← pow_mul, mul_left_comm X,
      ← pow_succ', scaleM, scaleM]
    exact v

include r2 in
lemma sectionTwo (P : ℤ[X]) :
    8 ∣ H (X^2*P.comp (X^4)) - H P - 4*P.coeff 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q p q => rw [add_comp, mul_add, map_add, map_add, coeff_add]; omega
  | monomial n a =>
    have v := dvd_mul_of_dvd_right (r2 n) a
    rw [mul_sub, mul_sub] at v
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      mul_left_comm (X^2), show (X:ℤ[X])^2*X^(4*n) = X^(4*n+2) by ring,
      scaleM, scaleM, coeff_C_mul_X_pow]
    by_cases z : n = 0
    · subst n; norm_num at v ⊢; omega
    simp [z,Ne.symm z] at v ⊢
    exact v
end Linear

section Counts
variable {U : ℕ → ℤ[X]} (u0 : U 0 = 0) (u1 : U 1 = 1)
    (ur : ∀ n, U (n+2) = X*U (n+1) + U n)
include u0 u1 ur

lemma fibZero (a : ℕ) : (U a).coeff 0 = (a:ℤ)%2 := by
  induction a with
  | zero => simp [u0]
  | succ a ih => have := U_constant u0 u1 ur a; omega

lemma fibOne (a : ℕ) : (U (a+1)).coeff 1 + (U a).coeff 1 = ((a:ℤ)+1)/2 := by
  induction a with
  | zero => simp [u0,u1, coeff_one]
  | succ a ih =>
    rw [show a+1+1 = a+2 by omega, ur, coeff_add, coeff_X_mul]
    have := fibZero u0 u1 ur (a+1)
    omega
end Counts
section State
variable {U : ℕ → ℤ[X]} (u0 : U 0 = 0) (u1 : U 1 = 1)
    (ur : ∀ n, U (n+2) = X*U (n+1) + U n)
include u0 u1 ur
variable {H : ℤ[X] →ₗ[ℤ] ℤ} (four : ∀ P, 4 ∣ H P)
  (r0 : ∀ n : ℕ, 8 ∣ H (X^(4*n)) - (if n = 0 then 4 else if n = 1 then 4 else 0))
  (r1 : ∀ n : ℕ, 8 ∣ H (X^(4*n+1)) - H (X^(2*n)))
  (r2 : ∀ n : ℕ, 8 ∣ H (X^(4*n+2)) - H (X^n) - (if n = 0 then 4 else 0))

include four
lemma evenIndex (a : ℕ) (Z : ℤ[X]) :
    8 ∣ H ((U (2*a)).comp Z) - H (Z*(U a).comp (Z^2)) := by
  cases a with
  | zero => simp [u0]
  | succ a =>
    have f := frobenius four Z (U (a+1)) Z
    have g := four ((U (a+1)*U a).comp Z)
    rw [(U_double u0 u1 ur a).2, add_comp, mul_comp, X_comp, pow_comp, mul_comp,
      show (2:ℤ[X]).comp Z = 2 by simp, map_add, twice]
    omega

lemma oddIndex (a : ℕ) (Z : ℤ[X]) :
    8 ∣ H ((U (2*a+1)).comp Z) -
        H ((U a).comp (Z^2)) - H ((U (a+1)).comp (Z^2)) := by
  have f := frobenius four 1 (U a) Z
  have g := frobenius four 1 (U (a+1)) Z
  simp only [one_mul] at f g
  rw [(U_double u0 u1 ur a).1, add_comp, pow_comp, pow_comp, map_add]
  omega

lemma aOdd (a : ℕ) : 8 ∣ H (U (2*a+1)) -
    H ((U a).comp (X^2)) - H ((U (a+1)).comp (X^2)) := by
  simpa using oddIndex u0 u1 ur four a X

include r0 in
lemma bOdd (a : ℕ) :
    8 ∣ H ((U (2*a+1)).comp (X^2)) - 4*(1 + ((a:ℤ)+1)/2) := by
  have f := oddIndex u0 u1 ur four a (X^2)
  rw [show ((X:ℤ[X])^2)^2 = X^4 by ring] at f
  have g := sectionZero r0 (U a)
  have h := sectionZero r0 (U (a+1))
  have k := U_constant u0 u1 ur a
  have l := fibOne u0 u1 ur a
  omega

include r2 in
lemma bEven (a : ℕ) :
    8 ∣ H ((U (2*a)).comp (X^2)) - H (U a) - 4*((a:ℤ)%2) := by
  have g := evenIndex u0 u1 ur four a (X^2)
  rw [show ((X:ℤ[X])^2)^2 = X^4 by ring] at g
  have h := sectionTwo r2 (U a)
  have k := fibZero u0 u1 ur a
  omega

include r1 in
lemma collapse (a : ℕ) :
    8 ∣ H (U (2*(2*a+1))) - H (U (2*a+1)) := by
  have g := evenIndex u0 u1 ur four (2*a+1) X
  rw [comp_X, (U_double u0 u1 ur a).1, add_comp, pow_comp, pow_comp, mul_add X, map_add] at g
  have p := frobenius four X (U a) (X^2)
  have q := frobenius four X (U (a+1)) (X^2)
  rw [show ((X:ℤ[X])^2)^2 = X^4 by ring] at p q
  have u := sectionOne r1 (U a)
  have v := sectionOne r1 (U (a+1))
  have b := aOdd u0 u1 ur four a
  omega

end State

section Recursion
variable {U : ℕ → ℤ[X]} (u0 : U 0 = 0) (u1 : U 1 = 1)
    (ur : ∀ n, U (n+2) = X*U (n+1) + U n)
include u0 u1 ur
variable {H : ℤ[X] →ₗ[ℤ] ℤ} (four : ∀ P, 4 ∣ H P)
  (r0 : ∀ n : ℕ, 8 ∣ H (X^(4*n)) - (if n = 0 then 4 else if n = 1 then 4 else 0))
  (r1 : ∀ n : ℕ, 8 ∣ H (X^(4*n+1)) - H (X^(2*n)))
  (r2 : ∀ n : ℕ, 8 ∣ H (X^(4*n+2)) - H (X^n) - (if n = 0 then 4 else 0))

variable {q : ℕ → ℤ}
  (link : ∀ a, 0 < a → 8 ∣ q a - H (U (2*a)) - 4)
  (flip : ∀ a, 0 < a → 8 ∣ q (2*a) - q a - 4)

include four r1 link in
lemma oddLink (a : ℕ) :
    8 ∣ q (2*a+1) - H (U (2*a+1)) - 4 := by
  have t := link (2*a+1) (by omega)
  have u := collapse u0 u1 ur four r1 a
  omega

include four r1 r2 link flip in
lemma stateEven (a : ℕ) (ha : 0 < a) : 8 ∣ H ((U (2*a)).comp (X^2)) - q a := by
  have s := bEven u0 u1 ur four r2 a
  rcases Nat.even_or_odd a with ⟨k,e⟩ | ⟨k,e⟩
  · rw [← two_mul] at e
    have v := link k (by omega)
    have u := flip k (by omega)
    subst a
    omega
  · have v := oddLink u0 u1 ur four r1 link k
    subst a
    omega

include four r0 r1 r2 link flip in
lemma oddDigits :
    (∀ a : ℕ, 0 < a → 8 ∣ q (4*a+1) - q a - 4*(((a:ℤ)+1)/2)) ∧
    (∀ a : ℕ, 8 ∣ q (4*a+3) - q (a+1) - 4*(((a:ℤ)+1)/2)) := by
  constructor
  · intro a ha
    have f := oddLink u0 u1 ur four r1 link (2*a)
    have g := aOdd u0 u1 ur four (2*a)
    have h := stateEven u0 u1 ur four r1 r2 link flip a ha
    have k := bOdd u0 u1 ur four r0 a
    rw [show 4*a+1 = 2*(2*a)+1 by omega]
    omega
  · intro a
    have f := oddLink u0 u1 ur four r1 link (2*a+1)
    have g := aOdd u0 u1 ur four (2*a+1)
    rw [show 2*a+1+1 = 2*(a+1) by omega] at g
    have h := stateEven u0 u1 ur four r1 r2 link flip (a+1) (by omega)
    have k := bOdd u0 u1 ur four r0 a
    rw [show 4*a+3 = 2*(2*a+1)+1 by omega]
    omega
end Recursion

section Match
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
    (s1 : s 1 = 1)
include se so hm hw ht s1
variable {U : ℕ → ℤ[X]} (u0 : U 0 = 0) (u1 : U 1 = 1)
    (ur : ∀ n, U (n+2) = X*U (n+1) + U n)
include u0 u1 ur

lemma matchNorm (H : ℤ[X] →ₗ[ℤ] ℤ) (hp : ∀ P, H P = M (X*W*P.comp T))
    (four : ∀ P, 4 ∣ H P)
    (a : ℕ) :
    let R := X*(W*(U a).comp T) - 2*(1+X)
    8 ∣ M (X*R*R) - H (U (2*a)) - 4 := by
  dsimp only
  have f := evenIndex u0 u1 ur four a X
  have g := frobenius four X (U a) X
  rw [comp_X] at f g
  rw [hp (X*U a^2), mul_comp, X_comp, pow_comp] at g
  have m := (baseMoments se so hm hw ht s1).2.2.2.2.1
  have v := W_even se so hm hw (X^2*(1+X)*(U a).comp T)
  have e : ∀ p : ℤ[X], X*(X*(W*p) - 2*(1+X))*(X*(W*p) - 2*(1+X)) =
      X*W*(T*p^2) + 2*(2*(X*(1+X)^2 - W*(X^2*(1+X)*p))) := by
    intro p
    rw [ht]
    ring
  rw [e, map_add, twice, twice, map_sub, m]
  omega
end Match

section Characteristic
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)

include se so hm hw in
lemma squareDiagonal (D : ℤ[X]) :
    4 ∣ M (X*(W*D)^2) - M ((1+X)*(W*D)) := by
  induction D using Polynomial.induction_on' with
  | add P Q p q =>
    have u := W_even se so hm hw (X*P*(W*Q))
    rw [mul_add, add_sq, mul_add X, mul_add X,
      show X*(2*(W*P)*(W*Q)) = 2*(W*(X*P*(W*Q))) by ring,
      mul_add (1+X), map_add, map_add, twice, map_add]
    omega
  | monomial n a =>
    have t := sqOdd se so hm hw (X^n)
    have e := W_even se so hm hw ((1+X)*X^n)
    rw [mul_left_comm W] at e
    have p := mul_dvd_mul (consecutive a) e
    have q := dvd_mul_of_dvd_right (show 4 ∣
        M (X*W^2*(X^n).comp (X^2)) - M ((1+X)*(W*X^n)) by omega) (a^2)
    rw [mul_sub, pow_comp, X_comp, ← pow_mul, Nat.mul_comm 2 n, pow_mul] at q
    rw [sub_mul] at p
    rw [← C_mul_X_pow_eq_monomial,
      show X*(W*(C a * X^n))^2 = C (a^2)*(X*W^2*(X^n)^2) by rw [map_pow]; ring,
      show (1+X)*(W*(C a * X^n)) = C a*((1+X)*(W*X^n)) by ring,
      scaleM, scaleM]
    omega

include hw in
lemma wMonic : W.Monic ∧ W.natDegree = 2 := by
  rw [hw, add_comm]
  have h : (1 + X : ℤ[X]).natDegree < (X^2 : ℤ[X]).natDegree := by
    have u := natDegree_add_le (1 : ℤ[X]) X
    simp at u ⊢
    omega
  exact ⟨(monic_X_pow 2).add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow 2)⟩

variable (s1 : s 1 = 1)
include se so hm hw s1

lemma splitEven {B : ℤ[X]} {n : ℕ} (hn : 4 ≤ n)
    (b : B.natDegree < n) (k : ∀ j < n, 2 ∣ M (X^(j+1)*B)) :
    ∃ D E : ℤ[X], D.natDegree+2 < n ∧ B = W*D + 2*E := by
  obtain ⟨mw,dw⟩ := wMonic hw
  have nw : W ≠ 1 := by intro e; rw [e,natDegree_one] at dw; omega
  let D := B /ₘ W
  let G := B %ₘ W
  have bp : G + W*D = B := modByMonic_add_div B W
  have rg : G.natDegree < 2 := (natDegree_modByMonic_lt B mw nw).trans_eq dw
  have gd : D.natDegree+2 < n := by
    unfold D
    rw [natDegree_divByMonic B mw,dw]; omega
  have p (j : ℕ) (hj : j < n) : 2 ∣ M (X^(j+1)*G) := by
    have h := k j hj
    rw [← bp, mul_add, map_add, mul_left_comm (X^(j+1)) W] at h
    have v := W_even se so hm hw (X^(j+1)*D)
    omega
  let c := G.coeff 0
  let d := G.coeff 1
  have r : G = C c + C d*X := by
    simpa [Finset.sum_range_succ, c, d] using G.as_sum_range_C_mul_X_pow' rg
  have v : ∀ j < n, 2 ∣ c*s (j+1) + d*s (j+2) := by
    intro j hj
    have x := p j hj
    rw [r, show X^(j+1)*(C c+C d*X) = C c*X^(j+1) + C d*X^(j+2) by ring,
      map_add,scaleM,scaleM,hm,hm] at x
    exact x
  have x := v 0 (by omega)
  have y := v 1 (by omega)
  have s2 : s 2 = 1 := (se 1).trans s1
  have s3 : s 3 = 2 := by rw [show s 3 = s 1+s 2 from so 1,s1,s2]; norm_num
  norm_num [s1,s2,s3] at x y
  obtain ⟨i,hi⟩ := (show 2 ∣ c by omega)
  obtain ⟨j,hj⟩ := (show 2 ∣ d by omega)
  refine ⟨D,C i + C j*X,gd,?_⟩
  rw [← bp, r, hi, hj, map_mul, map_mul]
  simp only [map_ofNat]
  ring
end Characteristic

section Duality
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)

variable (s1 : s 1 = 1)
include se so hm hw s1
/-- A characteristic polynomial R for the radical modulo two. This eliminates
the unknown mod-four correction B from a quadratic form. -/
lemma characteristic {n : ℕ} (hn : 4 ≤ n) {R B : ℤ[X]} (w : W ∣ R)
    (row : ∀ j, j+2 < n → 4 ∣ M (X^j*W*(X*R-(1+X))))
    (db : B.natDegree < n) (k : ∀ j < n, 2 ∣ M (X^(j+1)*B)) :
    4 ∣ M (X*B*B) - M (X*R*B) := by
  obtain ⟨D,E,d,rfl⟩ := splitEven se so hm hw s1 hn db k
  have h : 4 ∣ M (D*W*(X*R-(1+X))) := by
    conv_rhs => rw [D.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_assoc (C _), mul_assoc (C _), scaleM]
    exact dvd_mul_of_dvd_right (row j (by omega)) _
  have sq := squareDiagonal se so hm hw D
  rw [show D*W*(X*R-(1+X)) =
    X*R*(W*D) - (1+X)*(W*D) by ring, map_sub] at h
  have p : 2 ∣ M (X*R*E) := by
    obtain ⟨Z,r⟩ := w
    rw [r, show X*(W*Z)*E = W*(X*Z*E) by ring]
    exact W_even se so hm hw _
  rw [show X*(W*D+2*E)*(W*D+2*E) =
        X*(W*D)^2 + 2*(2*(X*E*(W*D+E))) by ring,
      show X*R*(W*D+2*E) = X*R*(W*D) + 2*(X*R*E) by ring,
      map_add, map_add, twice, twice, twice]
  omega

set_option maxHeartbeats 700000 in
lemma removeCorrection {n : ℕ} (hn : 4 ≤ n) {R Q P : ℤ[X]}
    (dr : R.natDegree < n) (w : W ∣ R)
    (row : ∀ j, j+2 < n → 4 ∣ M (X^j*W*(X*R-(1+X))))
    (dq : Q.natDegree < n) (ker : ∀ j < n, 4 ∣ M (X^(j+1)*Q))
    (dp : P.natDegree < n) (kp : ∀ j < n, 16 ∣ M (X^(j+1)*P))
    (agree : ∀ i, 2 ∣ (P-Q).coeff i) :
    16 ∣ M (X*Q*Q) + 2*M (X*R*Q) := by
  obtain ⟨B,eq,d⟩ := halve agree
  have db := d.trans_lt ((natDegree_sub_le P Q).trans_lt (max_lt dp dq))
  have k (j : ℕ) (hj : j < n) : 2 ∣ M (X^(j+1)*B) := by
    have t := dvd_trans (by decide : (4:ℤ) ∣ 16) (kp j hj)
    have u := dvd_sub t (ker j hj)
    rw [← map_sub, ← mul_sub, eq, mul_left_comm, twice] at u
    omega
  have c := characteristic se so hm hw s1 hn w row db k
  have hr := dot_dvd dr kp
  have hb := dot_dvd db kp
  have hq := dot_dvd dq kp
  have e : P = Q+2*B := by linear_combination eq
  rw [e, show X*R*(Q+2*B) = X*R*Q + 2*(X*R*B) by ring, map_add, twice] at hr
  rw [e, show X*B*(Q+2*B) = X*B*Q + 2*(X*B*B) by ring, map_add, twice] at hb
  rw [e, show X*Q*(Q+2*B) = X*Q*Q + 2*(X*B*Q) by ring, map_add, twice] at hq
  omega
end Duality

section Data
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
  (hm : ∀ i : ℕ, M (X^i) = s i)
  {A Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))
  (test : ∀ a j, j ≤ 4*a+1 →
    4 ∣ M (X^(j+1)*Q a) - (if j = 4*a+1 then 2 else 0))
include hm hq test in
lemma samplesOf (a j : ℕ) (hj : j ≤ 4*a+1) :
    4 ∣ M (X^(j+2)*A a) - 2*(s (j+1)+s (j+2)) - (if j = 4*a+1 then 2 else 0) := by
  have e := test a j hj
  rw [hq, show X^(j+1)*(X*A a-2*(1+X)) =
      X^(j+2)*A a - 2*(X^(j+1)+X^(j+2)) by ring, map_sub, twice, map_add, hm,hm] at e
  exact e

lemma periodOf (three : ∀ i, 2 ∣ s i + s (i+1) + s (i+2)) (j : ℕ) : 2 ∣ s j+s (j+3) := by
  have p := three j
  have q := three (j+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at q
  omega
end Data

section MoreRows
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
  {A : ℕ → ℤ[X]}
  (samples : ∀ a j, j ≤ 4*a+1 → 4 ∣ M (X^(j+2)*A a) -
    2*(s (j+1)+s (j+2)) - (if j = 4*a+1 then 2 else 0))
  (first : ∀ a, 4 ∣ M (X*A a))
  (period : ∀ j, 2 ∣ s j + s (j+3))

include samples period in
lemma tripleRow (a j : ℕ) (hj : j+2 ≤ 4*a+1) :
    4 ∣ M (X^(j+2)*A a) + M (X^(j+3)*A a) + M (X^(j+4)*A a) -
      (if j+2 = 4*a+1 then 2 else 0) := by
  have x := samples a j (by omega)
  have y := samples a (j+1) (by omega)
  have z := samples a (j+2) hj
  rw [if_neg (by omega)] at x y
  have h := period (j+1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at y z h
  omega

variable {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
  (a0 : A 0 = 0) (a1 : A 1 = W) (ar : ∀ a, A (a+2) = T*A (a+1)+A a)
  (mz : M W = 2) (os : 2 ∣ s 1 + s 3 - 1)

include samples period hw ht a0 a1 ar mz in
lemma initialSum (a : ℕ) : 4 ∣ M (A (a+1)) + M (A a) - 2 := by
  induction a with
  | zero => simp [a0,a1,mz]
  | succ a ih =>
    have x := tripleRow samples period (a+1) 0 (by omega)
    rw [if_neg (by omega), sub_zero] at x
    rw [show a+1+1 = a+2 by omega, ar, map_add,
      show T*A (a+1) = X^(0+2)*A (a+1) + X^(0+3)*A (a+1) + X^(0+4)*A (a+1) by
        rw [ht,hw]; ring, map_add, map_add]
    omega

include samples period first os in
lemma bridgeRow (a j : ℕ) (hj : j ≤ 4*a+2)
    (init : 4 ∣ M (A (a+1)) + M (A a) - 2) :
    4 ∣ M (X^j*A (a+1)) + M (X^j*A a) + M (X^(j+1)*A a) +
        M (X^(j+2)*A (a+1)) + M (X^(j+3)*A (a+1)) -
      (if j = 4*a+2 then 2 else 0) := by
  have x := samples (a+1) j (by omega)
  have y := samples (a+1) (j+1) (by omega)
  rw [if_neg (by omega)] at x y
  have f := first a
  have g := first (a+1)
  cases j with
  | zero =>
    rw [pow_zero, one_mul, one_mul, show 0+1 = 1 by decide, pow_one, if_neg (by omega)]
    simp only [Nat.reduceAdd,Nat.zero_add] at x y ⊢
    omega
  | succ j =>
    have z := samples a j (by omega)
    have p := period (j+1)
    have d : 4 ∣ M (X^(j+1)*A (a+1)) + M (X^(j+1)*A a) := by
      cases j with
      | zero => rw [show 0+1 = 1 by decide, pow_one]; omega
      | succ i =>
        have v := samples a i (by omega)
        have u := samples (a+1) i (by omega)
        rw [if_neg (by omega)] at v u
        rw [show i+1+1 = i+2 by omega]
        omega
    simp only [Nat.add_assoc, Nat.reduceAdd] at x y p ⊢
    split_ifs at z ⊢ <;> omega
end MoreRows

section DualRows
variable {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
  {A : ℕ → ℤ[X]} (a0 : A 0 = 0) (a1 : A 1 = W) (ar : ∀ a, A (a+2) = T*A (a+1)+A a)
  {R : ℕ → ℤ[X]} (hr : ∀ a, R a = A a + (X+X^2)*∑ j ∈ Finset.range a, A j)

include a0 a1 ar
lemma factorA (a : ℕ) : W ∣ A a := by
  induction a using Nat.twoStepInduction with
  | zero => simp [a0]
  | one => simp [a1]
  | more a u v => rw [ar]; exact dvd_add (dvd_mul_of_dvd_right v _) u

lemma telescopeA (a : ℕ) :
    T*(∑ j ∈ Finset.range (a+1), A j) = A (a+1) + A a - W := by
  induction a with
  | zero => simp [a0,a1]
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show a+1+1 = a+2 by omega, ar a]
    ring

include hr
lemma factorR (a : ℕ) : W ∣ R a := by
  rw [hr]
  exact dvd_add (factorA a0 a1 ar _) (dvd_mul_of_dvd_right
    (Finset.dvd_sum fun j _ => factorA a0 a1 ar j) _)

include hw ht
lemma degreeR (a : ℕ) :
    (R (a+1)).natDegree < 4*(a+1) ∧
    (R (a+1) + X^2*A (a+1)).natDegree < 4*(a+1)+1 := by
  have u : (∑ j ∈ Finset.range (a+1), A j).natDegree ≤ 4*a-2 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    have := (degree_A hw ht a0 a1 ar j).1
    omega
  have d := (degree_A hw ht a0 a1 ar (a+1)).1
  have v := natDegree_add_le (X : ℤ[X]) (X^2)
  have g := natDegree_mul_le (p := (X+X^2 : ℤ[X])) (q := ∑ j ∈ Finset.range (a+1), A j)
  have p := natDegree_add_le (A (a+1)) ((X+X^2)*∑ j ∈ Finset.range (a+1), A j)
  rw [← hr] at p
  have b := natDegree_mul_le (p := X^2) (q := A (a+1))
  have t := natDegree_add_le (R (a+1)) (X^2*A (a+1))
  rw [natDegree_X,natDegree_X_pow] at v
  rw [natDegree_X_pow] at b
  omega

lemma dualFormula (a : ℕ) :
    W*(X*R (a+1)-(1+X)) =
      A (a+1) + A a + X*A a + X^2*A (a+1) + X^3*A (a+1) +
      2*(X*A (a+1) - W*(1+X)) := by
  have t := telescopeA a0 a1 ar a
  rw [ht,hw] at t
  rw [hr,hw]
  linear_combination (1+X)*t
end DualRows

section Candidates
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (hm : ∀ i : ℕ, M (X^i) = s i)
    {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
    (s0 : s 0 = 0) (s1 : s 1 = 1)
variable
  {A : ℕ → ℤ[X]} (a0 : A 0 = 0) (a1 : A 1 = W) (ar : ∀ a, A (a+2) = T*A (a+1)+A a)
  {R : ℕ → ℤ[X]} (hr : ∀ a, R a = A a + (X+X^2)*∑ j ∈ Finset.range a, A j)

  (data : ∀ a j, j ≤ 4*a+1 → 4 ∣ M (X^(j+2)*A a) -
    2*(s (j+1)+s (j+2)) - (if j = 4*a+1 then 2 else 0))
  (first : ∀ a, 4 ∣ M (X*A a))
include se so hm hw ht s0 s1 a0 a1 ar hr data first

lemma lowRow (a j : ℕ) (hj : j ≤ 4*a+2) :
    4 ∣ M (X^j*W*(X*R (a+1)-(1+X))) - (if j = 4*a+2 then 2 else 0) := by
  have mz : M W = 2 := by
    have p : M 1 = 0 := by simpa [s0] using hm 0
    have q : M X = 1 := by simpa [s1] using hm 1
    rw [hw,map_add,map_add,p,q,hm,show s 2 = s 1 from se 1,s1]; norm_num
  have os : 2 ∣ s 1 + s 3 - 1 := by
    rw [show s 3 = s 1+s 2 from so 1,show s 2 = s 1 from se 1,s1]; norm_num
  have pr := periodOf (three se so)
  have r := initialSum data pr hw ht a0 a1 ar mz a
  have b := bridgeRow data first pr os a j hj r
  have t := W_even se so hm hw (X^j*(1+X))
  have v : 2 ∣ M (X^(j+1)*A (a+1)) := by
    obtain ⟨Z,h⟩ := factorA a0 a1 ar (a+1)
    rw [h,mul_left_comm]
    exact W_even se so hm hw _
  rw [mul_assoc, dualFormula hw ht a0 a1 ar hr]
  rw [show ∀ C D : ℤ[X], X^j*(C+D+X*D+X^2*C+X^3*C+2*(X*C-W*(1+X))) =
      X^j*C + X^j*D + X^(j+1)*D + X^(j+2)*C + X^(j+3)*C +
      2*(X^(j+1)*C - W*(X^j*(1+X))) by intros; ring]
  simp only [map_add, twice, map_sub]
  omega

lemma highRow (a j : ℕ) (hj : j ≤ 4*a+2) :
    4 ∣ M (X^j*W*(X*(R (a+1)+X^2*A (a+1))-(1+X))) := by
  have b := lowRow se so hm hw ht s0 s1 a0 a1 ar hr data first a j hj
  have t := tripleRow data (periodOf (three se so)) (a+1) (j+1) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at t
  rw [show X^j*W*(X*(R (a+1)+X^2*A (a+1))-(1+X)) =
    X^j*W*(X*R (a+1)-(1+X)) +
    (X^(j+3)*A (a+1)+X^(j+4)*A (a+1)+X^(j+5)*A (a+1)) by rw [hw]; ring,
    map_add,map_add,map_add]
  split_ifs at b t <;> omega
end Candidates

section Sieve
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (s0 : s 0 = 0) (s1 : s 1 = 1) (hm : ∀ i : ℕ, M (X^i) = s i)
    {K : ℕ → Prop}
    (hk : ∀ n, K n ↔ ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ j < n, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i)
include se so s0 s1 hm hk
variable {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
  {A : ℕ → ℤ[X]} (a0 : A 0 = 0) (a1 : A 1 = W) (ar : ∀ a, A (a+2) = T*A (a+1)+A a)
  {Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))
  {R : ℕ → ℤ[X]} (hr : ∀ a, R a = A a + (X+X^2)*∑ j ∈ Finset.range a, A j)
  {F : ℕ → ℤ} (hf : ∀ a, F a = M (X*Q a*Q a) + 2*M (X*R a*Q a))
include hw ht a0 a1 ar hq hr hf

set_option maxHeartbeats 1100000 in
lemma testsAtSize
    (norm : ∀ a, 0 < a → 8 ∣ M ((X*Q a)^2)-4)
    (a : ℕ) (ha : 0 < a) :
    (8 ∣ F a - M (X*Q a*Q a)) ∧
    (K (4*a) → 16 ∣ F a) ∧
    (K (4*a+1) → 16 ∣ F a-8) := by
  obtain ⟨test,first⟩ := test_values se so s0 s1 hm hw ht a0 a1 ar hq
  have m1 : M X = 1 := by simpa [s1] using hm 1
  have dq := degree_Q hw ht a0 a1 ar hq
  have det := fun n d => @detectors M m1 A Q hq (fun j => (degree_A hw ht a0 a1 ar j).1)
    dq test first n d
  have data := samplesOf hm hq test
  have ke (j : ℕ) (hj : j ≤ 4*a) : 4 ∣ M (X^(j+1)*Q a) := by
    have u := test a j (by omega)
    rw [if_neg (by omega), sub_zero] at u
    exact u
  have wt (n : ℕ) (l : 4*a ≤ n) (u : n ≤ 4*a+1)
      (B : ℤ[X]) (d : B.natDegree < n) (w : W ∣ B)
      (rows : ∀ j, j+2 < n → 4 ∣ M (X^j*W*(X*B-(1+X)))) (k : K n) :
      16 ∣ M (X*Q a*Q a) + 2*M (X*B*Q a) := by
    obtain ⟨P,dp,kp,odd⟩ := (hk _).mp k
    have e j (hj : j < n) : 4 ∣ M (X^(j+1)*Q a) := ke j (by omega)
    obtain ⟨mq,dq'⟩ := dq a ha
    have v := compare_forms hm s1 (three se so) det ha l u mq dq' e dp
      (fun j hj => dvd_trans (by decide : (4:ℤ) ∣ 16) (kp j hj)) odd
    exact removeCorrection se so hm hw s1 (by omega) d w rows (by omega) e dp kp v.1
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  change a = b+1 at hb
  subst a
  obtain ⟨d,d'⟩ := degreeR hw ht a0 a1 ar hr b
  have w := factorR a0 a1 ar hr (b+1)
  rw [hf]
  refine ⟨?_,wt _ le_rfl (by omega) _ d w ?_,?_⟩
  · have p := dot_dvd d (fun j hj => ke j hj.le)
    omega
  · intro j hj
    have t := lowRow se so hm hw ht s0 s1 a0 a1 ar hr data first b j (by omega)
    rw [if_neg (by omega), sub_zero] at t
    exact t
  · intro high
    have u := wt _ (by omega) le_rfl _ d' (dvd_add w
      (dvd_mul_of_dvd_right (factorA a0 a1 ar _) _))
      (fun j hj => highRow se so hm hw ht s0 s1 a0 a1 ar hr data first b j (by omega)) high
    have p := ke 1 (by omega)
    have q := ke 2 (by omega)
    have g := norm (b+1) ha
    have e : X*(R (b+1)+X^2*A (b+1))*Q (b+1) =
        X*R (b+1)*Q (b+1) + (X*Q (b+1))^2 +
        2*(X^(1+1)*Q (b+1)+X^(2+1)*Q (b+1)) := by
      rw [hq]; ring
    rw [e,map_add,map_add,twice,map_add] at u
    omega
end Sieve

section Sieve
variable {s : ℕ → ℤ} {M : ℤ[X] →ₗ[ℤ] ℤ}
    (se : ∀ i, s (2*i) = s i) (so : ∀ i, s (2*i+1) = s i + s (i+1))
    (s0 : s 0 = 0) (s1 : s 1 = 1) (hm : ∀ i : ℕ, M (X^i) = s i)
    {K : ℕ → Prop}
    (hk : ∀ n, K n ↔ ∃ P : ℤ[X], P.natDegree < n ∧
      (∀ j < n, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i)
include se so s0 s1 hm hk
variable {W T : ℤ[X]} (hw : W = 1+X+X^2) (ht : T = X^2 * W)
  {A : ℕ → ℤ[X]} (a0 : A 0 = 0) (a1 : A 1 = W) (ar : ∀ a, A (a+2) = T*A (a+1)+A a)
  {Q : ℕ → ℤ[X]} (hq : ∀ a, Q a = X*A a - 2*(1+X))
  {R : ℕ → ℤ[X]} (hr : ∀ a, R a = A a + (X+X^2)*∑ j ∈ Finset.range a, A j)
  {F : ℕ → ℤ} (hf : ∀ a, F a = M (X*Q a*Q a) + 2*M (X*R a*Q a))
include hw ht a0 a1 ar hq hr hf

/- Adapted setup and even-index argument of @PythonProgrammer77.
The mod-16 scalar conditions and odd-index digit laws are new here. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/stern-shifted-hankel-determinants-nonvanishing.R1.lean#L1105-L1175 (via LTS Wiki)

set_option maxHeartbeats 3000000 in
lemma sieve :
    (∀ n, 2 ≤ n → K n → ∃ a, 0 < a ∧ 4*a ≤ n ∧ n ≤ 4*a+1) ∧
    (∀ a, 0 < a → (4 ∣ F a) ∧ (8 ∣ F (2*a) - F a - 4) ∧
      (8 ∣ F (4*a+1) - F a - 4*(((a:ℤ)+1)/2)) ∧
      (K (4*a) → 16 ∣ F a) ∧ (K (4*a+1) → 16 ∣ F a-8)) ∧
    (∀ a : ℕ, 8 ∣ F (4*a+3) - F (a+1) - 4*(((a:ℤ)+1)/2)) := by
  obtain ⟨U,u0,u1,ur⟩ := family 1 X
  have af (a : ℕ) : A a = W*(U a).comp T := by
    induction a using Nat.twoStepInduction with
    | zero => simp [a0,u0]
    | one => simp [a1,u1]
    | more a h k => rw [ar,ur,add_comp,mul_comp,X_comp,h,k]; ring
  have dq := degree_Q hw ht a0 a1 ar hq
  have m1 : M X = 1 := by simpa [s1] using hm 1
  have mt := (baseMoments se so hm hw ht s1).2.1
  obtain ⟨test,ex⟩ := test_values se so s0 s1 hm hw ht a0 a1 ar hq
  have det := fun n d => @detectors M m1 A Q hq (fun j => (degree_A hw ht a0 a1 ar j).1)
    dq test ex n d
  have he := three se so
  have ker (a j) (hj : j ≤ 4*a) : 4 ∣ M (X^(j+1)*Q a) := by
    have g := test a j (by omega)
    rw [if_neg (by omega), sub_zero] at g
    exact g
  have four (n : ℕ) := (pow_four se so hm hw ht s0 s1 n).1
  have norm (a : ℕ) (ha : 0 < a) : 8 ∣ M ((X*Q a)^2) - 4 := by
    have t := norm_U four (double_power se so hm hw ht s0 s1)
      (odd_power se so hm hw ht s0 s1) mt u0 u1 ur a ha
    apply shifted_square se so hm hw ht _ t
    rw [hq,af,ht]
    ring
  let q (a : ℕ) := M (X*Q a*Q a)
  have shift (a : ℕ) (ha : 0 < a) : 8 ∣ q (2*a) - q a - 4 := by
    obtain ⟨m,d⟩ := dq a ha
    obtain ⟨m',d'⟩ := dq (2*a) (by omega)
    let P := X*(Q a).comp (X^2)
    have mp : P.Monic := monic_X.mul (m.comp (monic_X_pow 2) (by simp))
    have dp : P.natDegree = 4*(2*a)-1 := by
      unfold P
      rw [natDegree_mul (monic_X.ne_zero) (m.comp (monic_X_pow 2) (by simp)).ne_zero,
        natDegree_comp,d,natDegree_X,natDegree_X_pow]
      omega
    have po : ∃ i, ¬ 2 ∣ P.coeff i := by
      refine ⟨P.natDegree,?_⟩
      rw [coeff_natDegree,mp.leadingCoeff]; norm_num
    have y := (compare_forms hm s1 he det (show 0 < 2*a by omega) le_rfl (by omega) m' d'
      (fun _ hj => ker _ _ hj.le) (show P.natDegree < 4*(2*a) by omega)
      (fun _ hj => doubled_kernel se so hm (ker a) _ hj.le) po).2
    unfold P at y
    rw [doubled_form se so hm] at y
    have g := norm a ha
    unfold q
    omega
  have c := testsAtSize se so s0 s1 hm hk hw ht a0 a1 ar hq hr hf norm
  have flip (a : ℕ) (ha : 0 < a) : 8 ∣ F (2*a) - F a - 4 := by
    have p := shift a ha
    unfold q at p
    have x := (c a ha).1
    have y := (c (2*a) (by omega)).1
    omega
  obtain ⟨H,hp,div4⟩ := pullback M W T (fun n => (pow_four se so hm hw ht s0 s1 n).2.1)
  have power (n : ℕ) : H (X^n) = M (X*W*T^n) := by rw [hp,pow_comp,X_comp]
  obtain ⟨r,g,b⟩ := sections se so hm hw ht s0 s1
  simp_rw [← power] at r g b
  have lk (a : ℕ) (ha : 0 < a) : 8 ∣ F a - H (U (2*a)) - 4 := by
    have t := (c a ha).1
    rw [hq,af] at t
    have y := matchNorm se so hm hw ht s1 u0 u1 ur H hp div4 a
    dsimp only at y
    omega
  obtain ⟨od,oth⟩ := oddDigits u0 u1 ur div4 r g b lk flip
  refine ⟨?_,?_,oth⟩
  · intro n hn h
    obtain ⟨P,hp,k,o⟩ := (hk _).mp h
    obtain ⟨a,ha,x,y,_⟩ := exceptional hm s1 he det hn hp
      (fun j hj => dvd_trans (by decide : (4:ℤ) ∣ 16) (k _ hj)) o
    exact ⟨a,ha,x,y⟩
  · intro a ha
    have l := lk a ha
    have u := div4 (U (2*a))
    exact ⟨by omega,flip a ha,od a ha,(c a ha).2⟩
end Sieve

/- Any function satisfying these digit laws suffices. All arguments on
the right are smaller. In particular no moment computation is required
to use the first test. -/
section Digits
variable {b : ℕ → ℤ} (baseBit : b 1 = 0)
  (ev : ∀ a, 0 < a → b (2*a) = (b a+1)%2)
  (one : ∀ a, 0 < a → b (4*a+1) = (b a + ((a:ℤ)+1)/2)%2)
  (threeBit : ∀ a : ℕ, b (4*a+3) = (b (a+1) + ((a:ℤ)+1)/2)%2)
include baseBit ev one threeBit

lemma digitRec {F : ℕ → ℤ} (f1 : 16 ∣ F 1)
    (fe : ∀ a, 0 < a → 8 ∣ F (2*a)-F a-4)
    (fp : ∀ a, 0 < a → 8 ∣ F (4*a+1)-F a-4*(((a:ℤ)+1)/2))
    (fm : ∀ a : ℕ, 8 ∣ F (4*a+3)-F (a+1)-4*(((a:ℤ)+1)/2))
    (n : ℕ) (hn : 0 < n) : 8 ∣ F n-4*b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases j : n = 1
    · subst n; rw [baseBit]; omega
    have h : (∃ a, 0 < a ∧ n = 2*a) ∨ (∃ a, 0 < a ∧ n = 4*a+1) ∨ (∃ a, n = 4*a+3) := by
      by_cases y : n%2 = 0
      · exact Or.inl ⟨n/2,by omega,by omega⟩
      by_cases t : n%4 = 1
      · exact Or.inr (Or.inl ⟨n/4,by omega,by omega⟩)
      exact Or.inr (Or.inr ⟨n/4,by omega⟩)
    rcases h with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩|⟨a,rfl⟩
    · have x := fe a ha
      have u := ih a (by omega) ha
      rw [ev a ha]
      omega
    · have x := fp a ha
      have u := ih a (by omega) ha
      rw [one a ha]
      omega
    · have x := fm a
      have u := ih (a+1) (by omega) (by omega)
      rw [threeBit]
      omega

/-- Digit certificate for both exceptional residue classes. -/
lemma safePair (a n : ℕ) (ha : 0 < a) (bit : b a = 1)
    (size : n = 4*a ∨ n = 4*a+1) :
    (Matrix.of fun i j : Fin n => (stern (i.val+j.val+1) : ℤ)).det ≠ 0 := by
  obtain ⟨M,hm⟩ := moments (fun i => (stern i : ℤ))
  let W : ℤ[X] := 1+X+X^2
  let T : ℤ[X] := X^2*W
  obtain ⟨A,a0,a1,ar⟩ := family W T
  let Q (a : ℕ) := X*A a - 2*(1+X)
  let R (a : ℕ) := A a + (X+X^2)*∑ j ∈ Finset.range a, A j
  let F (a : ℕ) := M (X*Q a*Q a) + 2*M (X*R a*Q a)
  let K := fun m : ℕ => ∃ P : ℤ[X], P.natDegree < m ∧
      (∀ j < m, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
  have sk := sieve (K := K) (Q := Q) (R := R) (F := F) stern_e stern_o
    (by simp [stern]) (by simp [stern]) hm (fun _ => Iff.rfl)
    (show W = 1+X+X^2 from rfl) (show T = X^2*W from rfl)
    a0 a1 ar (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have base : 16 ∣ F 1 := (sk.2.1 1 (by decide)).2.2.2.1
    (size_four (K := K) hm (fun _ => Iff.rfl))
  have relation := digitRec baseBit ev one threeBit base
    (fun i hi => (sk.2.1 i hi).2.1) (fun i hi => (sk.2.1 i hi).2.2.1) sk.2.2 a ha
  intro zero
  have k := necessary (K := K) hm (fun _ => Iff.rfl) (show 0 < n by omega) zero
  have z := (sk.2.1 a ha).2.2.2
  rcases size with rfl|rfl
  · have e := z.1 k
    omega
  · have e := z.2 k
    omega
end Digits

/-- Unconditional separation of odd-indexed blocks.
For b odd, at most one of the four sizes 16*b-4, 16*b-3,
16*b+4, 16*b+5 can be singular. This pair is not related by doubling. -/
lemma oddSeparation (b : ℕ) (hb : Odd b) (m n : ℕ)
    (hm' : m = 16*b-4 ∨ m = 16*b-3 ∨ m = 16*b+4 ∨ m = 16*b+5)
    (hn' : n = 16*b-4 ∨ n = 16*b-3 ∨ n = 16*b+4 ∨ n = 16*b+5)
    (dm : (Matrix.of fun i j : Fin m => (stern (i.val+j.val+1) : ℤ)).det = 0)
    (dn : (Matrix.of fun i j : Fin n => (stern (i.val+j.val+1) : ℤ)).det = 0) : m = n := by
  obtain ⟨M,hm⟩ := moments (fun i => (stern i : ℤ))
  let W : ℤ[X] := 1+X+X^2
  let T : ℤ[X] := X^2*W
  obtain ⟨A,a0,a1,ar⟩ := family W T
  let Q (a : ℕ) := X*A a - 2*(1+X)
  let R (a : ℕ) := A a + (X+X^2)*∑ j ∈ Finset.range a, A j
  let F (a : ℕ) := M (X*Q a*Q a) + 2*M (X*R a*Q a)
  let K := fun m : ℕ => ∃ P : ℤ[X], P.natDegree < m ∧
      (∀ j < m, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
  have sk := sieve (K := K) (Q := Q) (R := R) (F := F) stern_e stern_o
    (by simp [stern]) (by simp [stern]) hm (fun _ => Iff.rfl)
    (show W = 1+X+X^2 from rfl) (show T = X^2*W from rfl)
    a0 a1 ar (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨i,hi⟩ := hb
  have ek := fun {k : ℕ} (hk : 0 < k) => necessary (K := K) hm (fun _ => Iff.rfl) hk
  have x := (sk.2.1 b (by omega)).2.2.1
  have y := sk.2.2 (b-1)
  rw [show b-1+1 = b by omega, show 4*(b-1)+3 = 4*b-1 by omega] at y
  have assign (k : ℕ) (t : k = 16*b-4 ∨ k = 16*b-3 ∨ k = 16*b+4 ∨ k = 16*b+5)
      (h : K k) :
      (k = 16*b-4 ∧ 16 ∣ F (4*b-1)) ∨ (k = 16*b-3 ∧ 16 ∣ F (4*b-1)-8) ∨
      (k = 16*b+4 ∧ 16 ∣ F (4*b+1)) ∨ (k = 16*b+5 ∧ 16 ∣ F (4*b+1)-8) := by
    have l := (sk.2.1 (4*b-1) (by omega)).2.2.2
    have r := (sk.2.1 (4*b+1) (by omega)).2.2.2
    rcases t with t|t|t|t
    · exact Or.inl ⟨t,l.1 ((show k = 4*(4*b-1) by omega) ▸ h)⟩
    · exact Or.inr (Or.inl ⟨t,l.2 ((show k = 4*(4*b-1)+1 by omega) ▸ h)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨t,r.1 ((show k = 4*(4*b+1) by omega) ▸ h)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,r.2 ((show k = 4*(4*b+1)+1 by omega) ▸ h)⟩))
  have f := assign m hm' (ek (by omega) dm)
  have g := assign n hn' (ek (by omega) dn)
  omega

/-- Lower member of a pair that survives the two-bit scalar test. -/
def H1 : Prop :=
  ∀ (M : ℤ[X] →ₗ[ℤ] ℤ), (∀ j : ℕ, M (X^j) = (stern j : ℤ)) →
    let W : ℤ[X] := 1+X+X^2
    ∀ A : ℕ → ℤ[X], A 0 = 0 → A 1 = W →
      (∀ j, A (j+2) = X^2*W*A (j+1)+A j) →
    ∀ a : ℕ, 2 ≤ a →
      let Q := X*A a-2*(1+X)
      let R := A a+(X+X^2)*∑ j ∈ Finset.range a, A j
      16 ∣ M (X*Q*Q) + 2*M (X*R*Q) →
      (Matrix.of fun i j : Fin (4*a) => (stern (i.val+j.val+1) : ℤ)).det ≠ 0

/-- Upper member of a pair that survives the two-bit scalar test. -/
def H2 : Prop :=
  ∀ (M : ℤ[X] →ₗ[ℤ] ℤ), (∀ j : ℕ, M (X^j) = (stern j : ℤ)) →
    let W : ℤ[X] := 1+X+X^2
    ∀ A : ℕ → ℤ[X], A 0 = 0 → A 1 = W →
      (∀ j, A (j+2) = X^2*W*A (j+1)+A j) →
    ∀ a : ℕ, 2 ≤ a →
      let Q := X*A a-2*(1+X)
      let R := A a+(X+X^2)*∑ j ∈ Finset.range a, A j
      16 ∣ M (X*Q*Q) + 2*M (X*R*Q) - 8 →
      (Matrix.of fun i j : Fin (4*a+1) => (stern (i.val+j.val+1) : ℤ)).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_stern_shifted_hankel_determinants_nonvanishing.main := by
  intro h1 h2 n hn ne
  by_cases tiny : n = 1
  · subst n
    simp [stern]
  obtain ⟨M,hm⟩ := moments (fun i => (stern i : ℤ))
  let W : ℤ[X] := 1+X+X^2
  let T : ℤ[X] := X^2*W
  obtain ⟨A,a0,a1,ar⟩ := family W T
  let Q (a : ℕ) := X*A a - 2*(1+X)
  let R (a : ℕ) := A a + (X+X^2)*∑ j ∈ Finset.range a, A j
  let F (a : ℕ) := M (X*Q a*Q a) + 2*M (X*R a*Q a)
  let K := fun m : ℕ => ∃ P : ℤ[X], P.natDegree < m ∧
      (∀ j < m, 16 ∣ M (X^(j+1)*P)) ∧ ∃ i, ¬ 2 ∣ P.coeff i
  have sk := sieve (K := K) (Q := Q) (R := R) (F := F) stern_e stern_o
    (by simp [stern]) (by simp [stern]) hm (fun _ => Iff.rfl)
    (show W = 1+X+X^2 from rfl) (show T = X^2*W from rfl)
    a0 a1 ar (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have base : 16 ∣ F 1 := (sk.2.1 1 (by decide)).2.2.2.1
    (size_four (K := K) hm (fun _ => Iff.rfl))
  intro zero
  have k := necessary (K := K) hm (fun _ => Iff.rfl) hn zero
  obtain ⟨a,ha,l,u⟩ := sk.1 n (by omega) k
  have c := (sk.2.1 a ha).2.2.2
  rcases (show n = 4*a ∨ n = 4*a+1 by omega) with rfl|rfl
  · exact h1 M hm A a0 a1 ar a (by omega) (c.1 k) zero
  · have v := c.2 k
    have big : 2 ≤ a := by
      by_contra! bad
      have e : a = 1 := by omega
      subst a
      omega
    exact h2 M hm A a0 a1 ar a big v zero

end OMA.R_stern_shifted_hankel_determinants_nonvanishing_R3
