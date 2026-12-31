import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H4.R2.H2.R1 of step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H4.R2.H2
-- Credit: @dronhond

/-! A block substitution for three quaternary coefficient matrices.

The order 18 data are from the C3 × C3 construction of order 9(q+1) at
https://www.cs.uleth.ca/~zaitsevv/quaternaryconstructions.html .
Here we use three disjoint integer selectors. Their Gram identity allows
a substitution at any coefficient size satisfying three cross identities.
The integer row expansion adapts our proof of the Welch construction in
https://github.com/lefttosolve2/open-math-agents/pull/402388 .
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2_H2_R1

open ButsonHadamardMatrix

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
/-- Certificate on the 18 coefficient rows. Each complex unit is encoded
by the signs of its real part minus and plus its imaginary part. -/
private theorem certificate :
  ∃ R S : Fin 18 → Fin 18 → Fin 3 → Bool,
    let c (x : Bool) : ℤ := if x then -1 else 1
    let form (p : Fin 3 → Fin 3 → ℤ) (z : ℤ) :=
      (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧ p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z
    ∀ i k,
      let P (a b : Fin 3) := ∑ j, (c (R i j a) * c (R k j b) + c (S i j a) * c (S k j b))
      let Q (a b : Fin 3) := ∑ j, (c (S i j a) * c (R k j b) - c (R i j a) * c (S k j b))
      form P (if i = k then 36 else 0) ∧ form Q 0 := by
  let v0 : Fin 3 → Bool := ![false,false,false]
  let v2 : Fin 3 → Bool := ![false,true,false]
  let v3 : Fin 3 → Bool := ![true,true,false]
  let v4 : Fin 3 → Bool := ![false,false,true]
  let v5 : Fin 3 → Bool := ![true,false,true]
  let v7 : Fin 3 → Bool := ![true,true,true]
  let R : Fin 18 → Fin 18 → Fin 3 → Bool := ![
    ![v2,v7,v4,v2,v3,v5,v2,v2,v0,v4,v5,v5,v4,v0,v4,v2,v2,v7],
    ![v4,v2,v7,v5,v2,v3,v0,v2,v2,v5,v4,v5,v4,v4,v0,v7,v2,v2],
    ![v7,v4,v2,v3,v5,v2,v2,v0,v2,v5,v5,v4,v0,v4,v4,v2,v7,v2],
    ![v2,v2,v0,v2,v7,v4,v2,v3,v5,v2,v2,v7,v4,v5,v5,v4,v0,v4],
    ![v0,v2,v2,v4,v2,v7,v5,v2,v3,v7,v2,v2,v5,v4,v5,v4,v4,v0],
    ![v2,v0,v2,v7,v4,v2,v3,v5,v2,v2,v7,v2,v5,v5,v4,v0,v4,v4],
    ![v2,v3,v5,v2,v2,v0,v2,v7,v4,v4,v0,v4,v2,v2,v7,v4,v5,v5],
    ![v5,v2,v3,v0,v2,v2,v4,v2,v7,v4,v4,v0,v7,v2,v2,v5,v4,v5],
    ![v3,v5,v2,v2,v0,v2,v7,v4,v2,v0,v4,v4,v2,v7,v2,v5,v5,v4],
    ![v5,v0,v7,v3,v5,v4,v5,v2,v5,v3,v2,v5,v7,v5,v7,v4,v7,v2],
    ![v7,v5,v0,v4,v3,v5,v5,v5,v2,v5,v3,v2,v7,v7,v5,v2,v4,v7],
    ![v0,v7,v5,v5,v4,v3,v2,v5,v5,v2,v5,v3,v5,v7,v7,v7,v2,v4],
    ![v5,v2,v5,v5,v0,v7,v3,v5,v4,v4,v7,v2,v3,v2,v5,v7,v5,v7],
    ![v5,v5,v2,v7,v5,v0,v4,v3,v5,v2,v4,v7,v5,v3,v2,v7,v7,v5],
    ![v2,v5,v5,v0,v7,v5,v5,v4,v3,v7,v2,v4,v2,v5,v3,v5,v7,v7],
    ![v3,v5,v4,v5,v2,v5,v5,v0,v7,v7,v5,v7,v4,v7,v2,v3,v2,v5],
    ![v4,v3,v5,v5,v5,v2,v7,v5,v0,v7,v7,v5,v2,v4,v7,v5,v3,v2],
    ![v5,v4,v3,v2,v5,v5,v0,v7,v5,v5,v7,v7,v7,v2,v4,v2,v5,v3]]
  let S : Fin 18 → Fin 18 → Fin 3 → Bool := ![
    ![v4,v2,v5,v3,v5,v0,v0,v0,v2,v5,v7,v0,v5,v5,v2,v3,v4,v5],
    ![v5,v4,v2,v0,v3,v5,v2,v0,v0,v0,v5,v7,v2,v5,v5,v5,v3,v4],
    ![v2,v5,v4,v5,v0,v3,v0,v2,v0,v7,v0,v5,v5,v2,v5,v4,v5,v3],
    ![v0,v0,v2,v4,v2,v5,v3,v5,v0,v3,v4,v5,v5,v7,v0,v5,v5,v2],
    ![v2,v0,v0,v5,v4,v2,v0,v3,v5,v5,v3,v4,v0,v5,v7,v2,v5,v5],
    ![v0,v2,v0,v2,v5,v4,v5,v0,v3,v4,v5,v3,v7,v0,v5,v5,v2,v5],
    ![v3,v5,v0,v0,v0,v2,v4,v2,v5,v5,v5,v2,v3,v4,v5,v5,v7,v0],
    ![v0,v3,v5,v2,v0,v0,v5,v4,v2,v2,v5,v5,v5,v3,v4,v0,v5,v7],
    ![v5,v0,v3,v0,v2,v0,v2,v5,v4,v5,v2,v5,v4,v5,v3,v7,v0,v5],
    ![v4,v5,v5,v2,v7,v2,v4,v4,v0,v5,v3,v0,v5,v7,v5,v5,v2,v4],
    ![v5,v4,v5,v2,v2,v7,v0,v4,v4,v0,v5,v3,v5,v5,v7,v4,v5,v2],
    ![v5,v5,v4,v7,v2,v2,v4,v0,v4,v3,v0,v5,v7,v5,v5,v2,v4,v5],
    ![v4,v4,v0,v4,v5,v5,v2,v7,v2,v5,v2,v4,v5,v3,v0,v5,v7,v5],
    ![v0,v4,v4,v5,v4,v5,v2,v2,v7,v4,v5,v2,v0,v5,v3,v5,v5,v7],
    ![v4,v0,v4,v5,v5,v4,v7,v2,v2,v2,v4,v5,v3,v0,v5,v7,v5,v5],
    ![v2,v7,v2,v4,v4,v0,v4,v5,v5,v5,v7,v5,v5,v2,v4,v5,v3,v0],
    ![v2,v2,v7,v0,v4,v4,v5,v4,v5,v5,v5,v7,v4,v5,v2,v0,v5,v3],
    ![v7,v2,v2,v4,v0,v4,v5,v5,v4,v7,v5,v5,v2,v4,v5,v3,v0,v5]]
  refine ⟨R,S,?_⟩
  unfold R S v0 v2 v3 v4 v5 v7
  decide +kernel

/-- Separate the letter coefficients from the block inner products. -/
private lemma separate {k n : ℕ} (r s : Fin k → Fin 3 → ℤ) (u v : Fin n → Fin 3 → ℤ) :
    (∑ j, ∑ q, (∑ a, r j a * u q a) * (∑ b, s j b * v q b)) =
      ∑ a, ∑ b, (∑ j, r j a * s j b) * (∑ q, u q a * v q b) := by
  have h : (∑ x : Fin k × Fin n, ∑ y : Fin 3 × Fin 3,
      (r x.1 y.1 * u x.2 y.1) * (s x.1 y.2 * v x.2 y.2)) =
      ∑ y : Fin 3 × Fin 3, ∑ x : Fin k × Fin n,
      (r x.1 y.1 * u x.2 y.1) * (s x.1 y.2 * v x.2 y.2) := Finset.sum_comm
  simp only [Fintype.sum_prod_type] at h
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-- Contraction against a symmetric three-by-three matrix of row products. -/
private lemma contract (p d : Fin 3 → Fin 3 → ℤ) (z : ℤ)
    (hd : ∀ a b, d a b = d b a)
    (hp : (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧
      p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z) :
    (∑ a, ∑ b, p a b * d a b) = z * (d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2) := by
  obtain ⟨di,h01,h02,h12⟩ := hp
  simp only [Fin.sum_univ_three,di,hd 1 0,hd 2 0,hd 2 1]
  linear_combination d 0 1 * h01 + d 0 2 * h02 + d 1 2 * h12

set_option maxHeartbeats 1500000 in
/-- Three signed selectors with symmetric row products can be substituted
into a triple of quaternary arrays with the indicated cross products. -/
theorem inflate {m n : ℕ} (T : Fin n → Fin n → Fin 3 → ℤ)
    (sel : ∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0)
    (sym : ∀ i k a b, (∑ j, T i j a * T k j b) = ∑ j, T i j b * T k j a)
    (gram : ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a * T k j b
      d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0)
    (R S : Fin m → Fin m → Fin 3 → Bool)
    (data :
      let c (x : Bool) : ℤ := if x then -1 else 1
      let form (p : Fin 3 → Fin 3 → ℤ) (z : ℤ) :=
        (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧ p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z
      ∀ i k,
        let P (a b : Fin 3) := ∑ j, (c (R i j a) * c (R k j b) + c (S i j a) * c (S k j b))
        let Q (a b : Fin 3) := ∑ j, (c (S i j a) * c (R k j b) - c (R i j a) * c (S k j b))
        form P (if i = k then 2*(m:ℤ) else 0) ∧ form Q 0) :
    ∃ M, IsButsonHadamard (n := m*n) 4 M := by
  let c (x : Bool) : ℤ := if x then -1 else 1
  let X (i j : Fin m) (a : Fin 3) := c (R i j a)
  let Y (i j : Fin m) (a : Fin 3) := c (S i j a)
  let e : Fin (m*n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let V (r : Fin m → Fin m → Fin 3 → ℤ) (i j : Fin m × Fin n) :=
    ∑ a, r i.1 j.1 a * T i.2 j.2 a
  have sign (u : Fin 3 → Bool) (p q : Fin n) :
      (∑ a, c (u a) * T p q a) = 1 ∨ (∑ a, c (u a) * T p q a) = -1 := by
    obtain ⟨a,h,hz⟩ := sel p q
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
      (fun b _ ne => by rw [hz b ne,mul_zero])]
    cases hb : u a <;> simp [c] <;> omega
  let D (i k : Fin m × Fin n) (a b : Fin 3) := ∑ j, T i.2 j a * T k.2 j b
  have dot (r s : Fin m → Fin m → Fin 3 → ℤ) (i k : Fin m × Fin n) :
      (∑ j, V r i (e j) * V s k (e j)) =
        ∑ a, ∑ b, (∑ j, r i.1 j a * s k.1 j b) * D i k a b := by
    rw [e.sum_comp (fun j => V r i j * V s k j), Fintype.sum_prod_type]
    exact separate (r i.1) (s k.1) (T i.2) (T k.2)
  let U : Matrix (Fin (m*n)) (Fin (m*n)) ℤ := Matrix.of fun i j => V X (e i) (e j)
  let W : Matrix (Fin (m*n)) (Fin (m*n)) ℤ := Matrix.of fun i j => V Y (e i) (e j)
  apply ButsonSignedBlockCompression.of_blocks U W
  · intro i j
    exact ⟨sign (R (e i).1 (e j).1) (e i).2 (e j).2,
      sign (S (e i).1 (e j).1) (e i).2 (e j).2⟩
  · intro i k
    let P (a b : Fin 3) := ∑ j, (X (e i).1 j a * X (e k).1 j b + Y (e i).1 j a * Y (e k).1 j b)
    have h := contract P (D (e i) (e k)) (if (e i).1 = (e k).1 then 2*(m:ℤ) else 0)
      (sym (e i).2 (e k).2) (data (e i).1 (e k).1).1
    simp only [U,W,Matrix.of_apply,Finset.sum_add_distrib,dot]
    simp only [P, Finset.sum_add_distrib, add_mul] at h
    rw [h]
    have g := gram (e i).2 (e k).2
    change D (e i) (e k) 0 0 + D (e i) (e k) 1 1 + D (e i) (e k) 2 2 +
      D (e i) (e k) 0 2 - D (e i) (e k) 1 2 = _ at g
    rw [g]
    by_cases hik : i = k
    · subst k
      simp
      ring
    · have hne : ¬ ((e i).1 = (e k).1 ∧ (e i).2 = (e k).2) :=
        fun h' => hik (e.injective (Prod.ext h'.1 h'.2))
      simp only [if_neg hik]
      by_cases hi : (e i).1 = (e k).1
      · have hk : (e i).2 ≠ (e k).2 := fun he => hne ⟨hi,he⟩
        simp [hk]
      · simp [hi]
  · intro i k
    let Q (a b : Fin 3) := ∑ j, (Y (e i).1 j a * X (e k).1 j b - X (e i).1 j a * Y (e k).1 j b)
    have h := contract Q (D (e i) (e k)) 0
      (sym (e i).2 (e k).2) (data (e i).1 (e k).1).2
    simp only [U,W,Matrix.of_apply,Finset.sum_sub_distrib,dot]
    simp only [Q, Finset.sum_sub_distrib, sub_mul,zero_mul] at h
    exact h

set_option maxHeartbeats 1200000 in
/-- The off-diagonal positions are split by agreement of the two signs.
Writing M = A+B and N = A-B+I gives the required weighted Gram identity. -/
theorem selectors {n : ℕ} (pair : ∃ M N : Fin n → Fin n → ℤ,
      (∀ i j, M i j = M j i) ∧ (∀ i j, N i j = N j i) ∧
      (∀ i, M i i = 0) ∧ (∀ i, N i i = 1) ∧
      (∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1) ∧
      (∀ i j, N i j = 1 ∨ N i j = -1) ∧
      (∀ i k, (∑ j, (M i j*M k j + N i j*N k j)) = if i=k then 2*(n:ℤ)-1 else 0) ∧
      ∀ i k, (∑ j, (N i j*M k j - M i j*N k j)) = 0) :
    ∃ T : Fin n → Fin n → Fin 3 → ℤ,
      (∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0) ∧
      (∀ i k a b, (∑ j, T i j a * T k j b) = ∑ j, T i j b * T k j a) ∧
      ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a * T k j b
             d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0 := by
  obtain ⟨M,N,ms,ns,md,nd,mo,no,g,h⟩ := pair
  let E (i j : Fin n) : ℤ := if i=j then 1 else 0
  let A (i j : Fin n) := if M i j = N i j then M i j else 0
  let B (i j : Fin n) := if M i j = N i j then 0 else M i j
  let T (i j : Fin n) : Fin 3 → ℤ := ![A i j,B i j,E i j]
  have sa (i k) : A k i = A i k := by simp only [A,ms k i,ns k i]
  have sb (i k) : B k i = B i k := by simp only [B,ms k i,ns k i]
  have hm (i j) : M i j = A i j + B i j := by unfold A B; split <;> simp
  have hn (i j) : N i j = A i j - B i j + E i j := by
    by_cases hij : i = j
    · subst j
      simp [A,B,E,md,nd]
    · have s := mo i j hij
      have t := no i j
      simp only [A,B,E,if_neg hij]
      split <;> omega
  have right (X : Fin n → Fin n → ℤ) (i k : Fin n) :
      (∑ j, X i j * E k j) = X i k := by simp [E,mul_ite]
  have left (X : Fin n → Fin n → ℤ) (i k : Fin n) :
      (∑ j, E i j * X k j) = X k i := by simp [E,ite_mul]
  have ab (i k) : (∑ j, A i j*B k j) = ∑ j, B i j*A k j := by
    have com := h i k
    simp only [hm,hn,add_mul,sub_mul,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,left,right,sa i k,sb i k] at com
    omega
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i=j
    · subst j
      refine ⟨2, by simp [T,E], ?_⟩
      intro b hb
      fin_cases b <;> simp [T,A,B,md] at hb ⊢
    · have s := mo i j hij
      by_cases w : M i j = N i j
      · refine ⟨0,by simpa [T,A,w] using no i j,?_⟩
        intro b hb
        fin_cases b <;> simp [T,B,A,E,hij,w] at hb ⊢
      · refine ⟨1,by simpa [T,B,w] using s,?_⟩
        intro b hb
        fin_cases b <;> simp [T,B,A,E,hij,w] at hb ⊢
  · intro i k a b
    fin_cases a <;> fin_cases b <;> simp [T,ab,right,left,sa i k,sb i k]
  · intro i k
    have eq := g i k
    simp only [hm,hn,add_mul,sub_mul,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,left,right,sa i k,sb i k] at eq
    simp [T,left,right]
    unfold E at eq ⊢
    split_ifs at eq ⊢ <;> omega

/-- Instantiate the order 18 certificate, i.e. the factor nine. -/
theorem nine {n : ℕ} (sel : ∃ T : Fin n → Fin n → Fin 3 → ℤ,
      (∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0) ∧
      (∀ i k a b, (∑ j, T i j a * T k j b) = ∑ j, T i j b * T k j a) ∧
      ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a * T k j b
             d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 18*n) 4 M := by
  obtain ⟨T,w,s,g⟩ := sel
  obtain ⟨R,S,h⟩ := certificate
  exact inflate T w s g R S h

/-- Normalized split conference pair for each prime power congruent to 1 mod 4.
The two diagonal values are important for the three disjoint selectors. -/
def H1 : Prop :=
  ∀ n p k : ℕ, p.Prime → p ≠ 2 → 0 < k → p ^ k % 4 = 1 → 2*n = p ^ k + 1 →
    ∃ M N : Fin n → Fin n → ℤ,
      (∀ i j, M i j = M j i) ∧ (∀ i j, N i j = N j i) ∧
      (∀ i, M i i = 0) ∧ (∀ i, N i i = 1) ∧
      (∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1) ∧
      (∀ i j, N i j = 1 ∨ N i j = -1) ∧
      (∀ i k, (∑ j, (M i j*M k j + N i j*N k j)) = if i=k then 2*(n:ℤ)-1 else 0) ∧
      ∀ i k, (∑ j, (N i j*M k j - M i j*N k j)) = 0

/-- Remaining odd half-orders. Both factors in the general array test
are strictly smaller than m to prevent a circular test at n = 1. -/
def H2 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m → (¬ ∃ a b : ℕ, a^2 + b^2 = 2*m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2*m = p^k+1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k+1 = 4*m) →
    (¬ ∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j*W b k j) = ∑ j, W b i j*W a k j) ∧
      ∀ i k, (∑ j, ((W 0 i j*W 0 k j + W 1 i j*W 1 k j) +
        (W 2 i j*W 2 k j + W 3 i j*W 3 k j))) =
          if i = k then 4*(m:ℤ) else 0) →
    (¬ ∃ C : Matrix (Fin (2*m)) (Fin (2*m)) ℤ,
      (∀ i, C i i = 0) ∧ (∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1) ∧
      (C.transpose = C ∨ C.transpose = -C) ∧
      C*C.transpose = (2*(m:ℤ) - 1) • 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p^k % 4 = 1 ∧ 2*m = 9*(p^k + 1)) →
    (¬ (∃ s n : ℕ, 1 < s ∧ 1 < n ∧ m = s*n ∧
      (∃ T : Fin n → Fin n → Fin 3 → ℤ,
        (∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0) ∧
        (∀ i k a b, (∑ j, T i j a*T k j b) = ∑ j, T i j b*T k j a) ∧
        ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a*T k j b
               d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0) ∧
      ∃ R S : Fin (2*s) → Fin (2*s) → Fin 3 → Bool,
        let c (x : Bool):ℤ := if x then -1 else 1
        let form (p : Fin 3 → Fin 3 → ℤ) (z:ℤ) :=
          (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧ p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z
        ∀ i k,
          let P (a b : Fin 3) := ∑ j, (c (R i j a)*c (R k j b) + c (S i j a)*c (S k j b))
          let Q (a b : Fin 3) := ∑ j, (c (S i j a)*c (R k j b) - c (R i j a)*c (S k j b))
          form P (if i = k then 2*((2*s:ℕ):ℤ) else 0) ∧ form Q 0)) →
    let phase (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i))*star (phase (u (j+k))) +
        phase (v (j+i))*star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2*m) 4 M

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2.H2 := by
  classical
  intro fields rest m hm odd noSum noDirect noHalf noQuad noConf phase noPair
  by_cases h : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k % 4 = 1 ∧ 2*m = 9*(p ^ k + 1)
  · obtain ⟨p,k,hp,ho,hk,hq,eq⟩ := h
    let n := (p^k+1)/2
    have hsize : 2*n = p^k+1 := by unfold n; omega
    rw [show 2*m = 18*n by omega]
    exact nine (selectors (fields n p k hp ho hk hq hsize))
  by_cases w : (∃ s n : ℕ, 1 < s ∧ 1 < n ∧ m = s*n ∧
      (∃ T : Fin n → Fin n → Fin 3 → ℤ,
        (∀ i j, ∃ a, (T i j a = 1 ∨ T i j a = -1) ∧ ∀ b, b ≠ a → T i j b = 0) ∧
        (∀ i k a b, (∑ j, T i j a * T k j b) = ∑ j, T i j b * T k j a) ∧
        ∀ i k, let d (a b : Fin 3) := ∑ j, T i j a * T k j b
               d 0 0 + d 1 1 + d 2 2 + d 0 2 - d 1 2 = if i=k then (n:ℤ) else 0) ∧
      ∃ R S : Fin (2*s) → Fin (2*s) → Fin 3 → Bool,
        let c (x : Bool) : ℤ := if x then -1 else 1
        let form (p : Fin 3 → Fin 3 → ℤ) (z : ℤ) :=
          (∀ a, p a a = z) ∧ p 0 1 + p 1 0 = 0 ∧ p 0 2 + p 2 0 = z ∧ p 1 2 + p 2 1 = -z
        ∀ i k,
          let P (a b : Fin 3) := ∑ j, (c (R i j a) * c (R k j b) + c (S i j a) * c (S k j b))
          let Q (a b : Fin 3) := ∑ j, (c (S i j a) * c (R k j b) - c (R i j a) * c (S k j b))
          form P (if i = k then 2*((2*s:ℕ):ℤ) else 0) ∧ form Q 0)
  · obtain ⟨s,n,_,_,eq,⟨T,sel,sym,gram⟩,R,S,test⟩ := w
    rw [eq,← mul_assoc]
    exact inflate T sel sym gram R S test
  exact rest m hm odd noSum noDirect noHalf noQuad noConf h w noPair


end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R2_H2_R1

