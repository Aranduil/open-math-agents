import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H4.R1.H2.R1 of step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R1.H2.R1.H4.R1.H2
-- Credit: @dronhond

/-! A tenfold construction from four sign matrices with quaternion Gram identities.

The complex form of the Welch array and both order families are listed at
https://www.cs.uleth.ca/~zaitsevv/quaternaryconstructions.html .
We verify the coefficient identities once and prove a block substitution theorem.
For q congruent to 1 modulo 4 we border two symmetric character blocks.
The reciprocal coordinates adapt our work in
https://github.com/lefttosolve2/open-math-agents/pull/401794 .
All character arguments are included here, using the ancestor correlation lemma.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1_H2_R1

open ButsonHadamardMatrix

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 6000 in
/-- A finite certificate independent of all block sizes.
Each selector contains a letter in Fin 4 and a sign bit. The tests record
the quaternion form of both coefficient matrices. -/
private theorem array :
  ∃ R S : Fin 10 → Fin 10 → Fin 4 × Bool,
    let c (u : Fin 4 × Bool) (a : Fin 4) : ℤ :=
      if a = u.1 then (if u.2 then -1 else 1) else 0
    let form (p : Fin 4 → Fin 4 → ℤ) (z : ℤ) :=
      (∀ a, p a a = z) ∧
        p 1 0 = -p 0 1 ∧ p 2 0 = -p 0 2 ∧ p 3 0 = -p 0 3 ∧
        p 1 2 = p 0 3 ∧ p 2 1 = -p 0 3 ∧
        p 1 3 = -p 0 2 ∧ p 3 1 = p 0 2 ∧
        p 2 3 = p 0 1 ∧ p 3 2 = -p 0 1
    ∀ i k : Fin 10,
      let P (x y : Fin 4) := ∑ j, (c (R i j) x * c (R k j) y + c (S i j) x * c (S k j) y)
      let Q (x y : Fin 4) := ∑ j, (c (S i j) x * c (R k j) y - c (R i j) x * c (S k j) y)
      form P (if i = k then 5 else 0) ∧ form Q 0 := by
  let R : Fin 10 → Fin 10 → Fin 4 × Bool := ![
    ![(1,false), (2,false), (0,false), (3,false), (2,false), (1,false), (2,false), (0,false), (0,false), (2,false)],
    ![(3,false), (3,false), (3,false), (0,false), (3,true), (0,true), (1,true), (3,true), (2,true), (1,false)],
    ![(3,false), (2,false), (1,true), (1,true), (3,false), (1,false), (3,true), (2,true), (1,false), (2,true)],
    ![(3,false), (1,false), (2,true), (2,true), (3,false), (2,true), (3,false), (1,false), (0,true), (1,true)],
    ![(1,false), (0,true), (0,false), (2,false), (2,true), (3,true), (3,false), (1,true), (2,false), (3,true)],
    ![(1,false), (2,true), (3,false), (0,true), (2,false), (1,true), (0,false), (3,false), (3,true), (2,true)],
    ![(1,false), (3,true), (2,true), (0,false), (2,true), (0,false), (0,false), (3,true), (2,true), (0,false)],
    ![(3,false), (3,true), (2,true), (2,false), (2,false), (0,false), (2,true), (1,true), (0,false), (0,true)],
    ![(1,false), (0,true), (2,false), (2,true), (0,true), (3,true), (2,true), (1,false), (3,false), (3,false)],
    ![(3,false), (2,false), (3,true), (0,true), (3,true), (1,false), (2,true), (3,false), (1,true), (0,false)]]
  let S : Fin 10 → Fin 10 → Fin 4 × Bool := ![
    ![(2,false), (0,false), (1,false), (3,false), (1,false), (3,false), (3,false), (0,false), (1,false), (3,false)],
    ![(0,false), (1,false), (2,false), (2,false), (0,false), (2,true), (0,true), (1,true), (2,true), (1,true)],
    ![(0,false), (0,false), (0,false), (3,true), (0,true), (3,false), (2,false), (0,true), (1,true), (2,true)],
    ![(0,false), (1,false), (0,true), (3,false), (0,true), (2,true), (1,true), (0,false), (2,false), (3,true)],
    ![(2,false), (1,false), (0,true), (3,true), (1,true), (2,true), (3,false), (0,true), (0,false), (1,false)],
    ![(2,false), (3,true), (3,false), (1,true), (1,false), (0,false), (0,true), (2,true), (1,true), (0,false)],
    ![(2,false), (1,true), (3,false), (0,true), (1,true), (2,false), (1,true), (3,false), (3,false), (1,true)],
    ![(0,false), (0,true), (1,true), (1,false), (1,false), (3,true), (1,true), (2,false), (3,true), (3,false)],
    ![(2,false), (3,true), (1,true), (1,false), (3,true), (0,false), (1,false), (2,false), (0,true), (0,true)],
    ![(0,false), (2,true), (1,true), (1,true), (0,false), (1,true), (0,false), (2,true), (3,false), (2,false)]]
  refine ⟨R, S, ?_⟩
  unfold R S
  decide +kernel

/-- Separate the letter coefficients from the block inner products. -/
private lemma separate {n : ℕ} (r s : Fin 10 → Fin 4 → ℤ) (u v : Fin n → Fin 4 → ℤ) :
    (∑ j, ∑ q, (∑ a, r j a * u q a) * (∑ b, s j b * v q b)) =
      ∑ a, ∑ b, (∑ j, r j a * s j b) * (∑ q, u q a * v q b) := by
  have h : (∑ x : Fin 10 × Fin n, ∑ y : Fin 4 × Fin 4,
      (r x.1 y.1 * u x.2 y.1) * (s x.1 y.2 * v x.2 y.2)) =
      ∑ y : Fin 4 × Fin 4, ∑ x : Fin 10 × Fin n,
      (r x.1 y.1 * u x.2 y.1) * (s x.1 y.2 * v x.2 y.2) := Finset.sum_comm
  simp only [Fintype.sum_prod_type] at h
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-- Contract a quaternion coefficient matrix against the block row products. -/
private lemma contract (p d : Fin 4 → Fin 4 → ℤ) (z : ℤ)
    (hd : d 0 1 - d 1 0 + d 2 3 - d 3 2 = 0 ∧
      d 0 2 - d 2 0 - d 1 3 + d 3 1 = 0 ∧
      d 0 3 - d 3 0 + d 1 2 - d 2 1 = 0)
    (hp : (∀ a, p a a = z) ∧
        p 1 0 = -p 0 1 ∧ p 2 0 = -p 0 2 ∧ p 3 0 = -p 0 3 ∧
        p 1 2 = p 0 3 ∧ p 2 1 = -p 0 3 ∧
        p 1 3 = -p 0 2 ∧ p 3 1 = p 0 2 ∧
        p 2 3 = p 0 1 ∧ p 3 2 = -p 0 1) :
    (∑ a, ∑ b, p a b * d a b) = z * ∑ a, d a a := by
  obtain ⟨e,f,g⟩ := hd
  obtain ⟨diag,h10,h20,h30,h12,h21,h13,h31,h23,h32⟩ := hp
  simp only [Fin.sum_univ_four,diag,h10,h20,h30,h12,h21,h13,h31,h23,h32]
  linear_combination p 0 1 * e + p 0 2 * f + p 0 3 * g

set_option maxHeartbeats 1200000 in
/-- The tenfold construction uses only the block Gram identities.
The three skew identities suffice even without pairwise amicability. -/
theorem tenfold {n : ℕ} (T : Fin n → Fin n → Fin 4 → ℤ)
    (signs : ∀ i j a, T i j a = 1 ∨ T i j a = -1)
    (skew : ∀ i k, let d (a b : Fin 4) := ∑ j, T i j a * T k j b
      d 0 1 - d 1 0 + d 2 3 - d 3 2 = 0 ∧
      d 0 2 - d 2 0 - d 1 3 + d 3 1 = 0 ∧
      d 0 3 - d 3 0 + d 1 2 - d 2 1 = 0)
    (gram : ∀ i k, (∑ a, ∑ j, T i j a * T k j a) = if i = k then 4*(n:ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 10*n) 4 M := by
  obtain ⟨R,S,test⟩ := array
  let c (u : Fin 4 × Bool) (a : Fin 4) : ℤ :=
    if a = u.1 then (if u.2 then -1 else 1) else 0
  let X (i j : Fin 10) := c (R i j)
  let Y (i j : Fin 10) := c (S i j)
  let e : Fin (10*n) ≃ Fin 10 × Fin n := finProdFinEquiv.symm
  let V (r : Fin 10 → Fin 10 → Fin 4 → ℤ) (i j : Fin 10 × Fin n) :=
    ∑ a, r i.1 j.1 a * T i.2 j.2 a
  have sign (u : Fin 4 × Bool) (p q : Fin n) :
      (∑ a, c u a * T p q a) = 1 ∨ (∑ a, c u a * T p q a) = -1 := by
    rcases u with ⟨a,b⟩
    cases b <;> simp [c,ite_mul] <;> have := signs p q a <;> omega
  let D (i k : Fin 10 × Fin n) (a b : Fin 4) := ∑ j, T i.2 j a * T k.2 j b
  have dot (r s : Fin 10 → Fin 10 → Fin 4 → ℤ) (i k : Fin 10 × Fin n) :
      (∑ j, V r i (e j) * V s k (e j)) =
        ∑ a, ∑ b, (∑ j, r i.1 j a * s k.1 j b) * D i k a b := by
    rw [e.sum_comp (fun j => V r i j * V s k j), Fintype.sum_prod_type]
    exact separate (r i.1) (s k.1) (T i.2) (T k.2)
  let U : Matrix (Fin (10*n)) (Fin (10*n)) ℤ := Matrix.of fun i j => V X (e i) (e j)
  let W : Matrix (Fin (10*n)) (Fin (10*n)) ℤ := Matrix.of fun i j => V Y (e i) (e j)
  apply ButsonSignedBlockCompression.of_blocks U W
  · intro i j
    exact ⟨sign (R (e i).1 (e j).1) (e i).2 (e j).2,
      sign (S (e i).1 (e j).1) (e i).2 (e j).2⟩
  · intro i k
    let P (a b : Fin 4) := ∑ j, (X (e i).1 j a * X (e k).1 j b + Y (e i).1 j a * Y (e k).1 j b)
    have h := contract P (D (e i) (e k)) (if (e i).1 = (e k).1 then 5 else 0)
      (skew (e i).2 (e k).2) (test (e i).1 (e k).1).1
    simp only [U,W,Matrix.of_apply,Finset.sum_add_distrib,dot]
    simp only [P, Finset.sum_add_distrib, add_mul] at h
    rw [h]
    change _ * (∑ a, ∑ j, T (e i).2 j a * T (e k).2 j a) = _
    rw [gram]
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
    let Q (a b : Fin 4) := ∑ j, (Y (e i).1 j a * X (e k).1 j b - X (e i).1 j a * Y (e k).1 j b)
    have h := contract Q (D (e i) (e k)) 0
      (skew (e i).2 (e k).2) (test (e i).1 (e k).1).2
    simp only [U,W,Matrix.of_apply,Finset.sum_sub_distrib,dot]
    simp only [Q, Finset.sum_sub_distrib, sub_mul,zero_mul] at h
    exact h

/-- Pairwise amicability is a sufficient special case. -/
theorem tenfold_amicable {n : ℕ} (T : Fin n → Fin n → Fin 4 → ℤ)
    (signs : ∀ i j a, T i j a = 1 ∨ T i j a = -1)
    (amic : ∀ i k a b, (∑ j, T i j a * T k j b) = ∑ j, T i j b * T k j a)
    (gram : ∀ i k, (∑ a, ∑ j, T i j a * T k j a) = if i = k then 4*(n:ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 10*n) 4 M := by
  refine tenfold T signs ?_ gram
  intro i k d
  have h (a b : Fin 4) : d a b = d b a := amic i k a b
  rw [h 1 0,h 3 2,h 2 0,h 3 1,h 3 0,h 2 1]
  omega

/-- Coordinates of the nonzero field elements, paired by a nonsquare reciprocal. -/
private lemma coordinates {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {s : ℕ} (hc : Fintype.card F = 2*s+1)
    (hm : Fintype.card F % 4 = 1) :
    ∃ a b : Fin s → F, Function.Injective a ∧
      (∀ i, quadraticChar F (a i) = 1) ∧ (∀ i, quadraticChar F (b i) = -1) ∧
      (∀ i j, quadraticChar F (b i - a j) = quadraticChar F (a i - b j)) ∧
      (∀ i j, quadraticChar F (b i - b j) = -quadraticChar F (a i - a j)) ∧
      ∀ g : F → ℤ, (∑ x, g x) = g 0 + ((∑ i, g (a i)) + ∑ i, g (b i)) := by
  classical
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one hF
  have zn : z ≠ 0 := by intro h; simp [h] at hz
  have hn : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  let T := {x : F // quadraticChar F x = 1}
  let f (x : F) := z/x
  have inv (x : F) : f (f x) = x := by
    simp [f, zn]
  have prod (x : F) (hx : x ≠ 0) : f x * x = z := div_mul_cancel₀ z hx
  have nz (x : T) : (x:F) ≠ 0 := by
    intro h
    have hh := x.property
    simp [h] at hh
  have cf (x : T) : quadraticChar F (f x) = -1 := by
    have h := congrArg (quadraticChar F) (prod x (nz x))
    rwa [map_mul, x.property, mul_one, hz] at h
  have sep (x y : T) : (x:F) ≠ f y := by
    intro h
    have hh := x.property
    rw [h,cf] at hh
    omega
  let u : Option (T ⊕ T) → F
    | none => 0
    | some (.inl x) => x
    | some (.inr x) => f x
  have ui : Function.Injective u := by
    rintro (_ | (x|x)) (_ | (y|y)) h
    · rfl
    · exact (nz y h.symm).elim
    · exact (div_ne_zero zn (nz y) h.symm).elim
    · exact (nz x h).elim
    · exact congrArg (fun v : T => some (Sum.inl v)) (Subtype.ext h)
    · exact (sep x y h).elim
    · exact (div_ne_zero zn (nz x) h).elim
    · exact (sep y x h.symm).elim
    · have hh : f x = f y := h
      exact congrArg (fun v : T => some (Sum.inr v))
        (Subtype.ext (by simpa only [inv] using congrArg f hh))
  have us : Function.Surjective u := by
    intro x
    by_cases hx : x = 0
    · exact ⟨none,hx.symm⟩
    rcases quadraticChar_dichotomy hx with h|h
    · exact ⟨some (.inl ⟨x,h⟩),rfl⟩
    · have hh := congrArg (quadraticChar F) (prod x hx)
      rw [map_mul,h,hz] at hh
      exact ⟨some (.inr ⟨f x,by omega⟩),inv x⟩
  let e := Equiv.ofBijective u ⟨ui,us⟩
  have card : Fintype.card T = s := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_option,Fintype.card_sum] at h
    omega
  let d : Fin s ≃ T := (Fintype.equivFinOfCardEq card).symm
  refine ⟨fun i => d i, fun i => f (d i), fun i j h => d.injective (Subtype.ext h),
    fun i => (d i).property, fun i => cf (d i), ?_, ?_, ?_⟩
  · intro i j
    have h : (f (d i) - d j) * (d i:F) = -1 * (((d i:F) - f (d j)) * (d j:F)) := by
      rw [sub_mul,prod _ (nz (d i)),sub_mul,prod _ (nz (d j))]
      ring
    have hh := congrArg (quadraticChar F) h
    simpa only [map_mul,(d i).property,(d j).property,hn,one_mul,mul_one] using hh
  · intro i j
    have h : (f (d i) - f (d j)) * ((d i:F) * d j) =
        -1 * (z * ((d i:F) - d j)) := by
      rw [sub_mul,← mul_assoc,prod _ (nz (d i)),mul_comm (d i:F) (d j:F),
        ← mul_assoc,prod _ (nz (d j))]
      ring
    have hh := congrArg (quadraticChar F) h
    simp only [map_mul,(d i).property,(d j).property,hn,hz,one_mul,mul_one] at hh
    simpa only [neg_one_mul] using hh
  · intro g
    rw [← e.sum_comp g,Fintype.sum_option,Fintype.sum_sum_type]
    change g 0 + ((∑ x : T, g x) + ∑ x : T, g (f x)) = _
    rw [← d.sum_comp (fun x : T => g x), ← d.sum_comp (fun x : T => g (f x))]

/-- On the first half of the paired coordinates, A + i B has row sum -1
and Gram matrix q I - 2 J.  Its real part vanishes on the diagonal. -/
private lemma characterBlocks {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {s : ℕ} (hc : Fintype.card F = 2*s+1)
    (hm : Fintype.card F % 4 = 1) :
    ∃ A B : Fin s → Fin s → ℤ,
      (∀ i j, A i j = A j i) ∧ (∀ i j, B i j = B j i) ∧
      (∀ i, A i i = 0) ∧ (∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      (∀ i, (∑ j, A i j) = -1) ∧ (∀ i, (∑ j, B i j) = 0) ∧
      (∀ i k, (∑ j, (A i j*A k j + B i j*B k j)) =
        (if i=k then 2*(s:ℤ)+1 else 0) - 2) ∧
      ∀ i k, (∑ j, (B i j*A k j - A i j*B k j)) = 0 := by
  obtain ⟨a,b,inj,ca,cb,ba,bb,splitSum⟩ := coordinates hF hc hm
  let A (i j : Fin s) := quadraticChar F (a i - a j)
  let B (i j : Fin s) := quadraticChar F (a i - b j)
  have sep (i j : Fin s) : a i ≠ b j := by
    intro h
    have he := ca i
    rw [h,cb] at he
    omega
  have zero (x : F) : (∑ t, quadraticChar F (x-t)) = 0 :=
    ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have rows (i : Fin s) : (∑ j, A i j) = -1 ∧ (∑ j, B i j) = 0 := by
    have h := zero (a i)
    have g := zero (b i)
    rw [splitSum] at h g
    simp only [sub_zero,ca] at h
    simp only [sub_zero,cb,ba,bb,Finset.sum_neg_distrib] at g
    unfold A B
    omega
  have hn : quadraticChar F (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  have swap (x y : F) : quadraticChar F (x-y) = quadraticChar F (y-x) := by
    rw [show x-y = -1 * (y-x) by ring,map_mul,hn,one_mul]
  refine ⟨A,B,fun i j => swap (a i) (a j),fun i j => (swap (a i) (b j)).trans (ba j i),
    fun i => by simp [A],fun i j hij => quadraticChar_dichotomy
    (sub_ne_zero.mpr (inj.ne hij)),fun i j => quadraticChar_dichotomy
      (sub_ne_zero.mpr (sep i j)),fun i => (rows i).1,fun i => (rows i).2,?_,?_⟩
  · intro i k
    have h := QuaternaryPaley.correlation hF (a i) (a k)
    rw [splitSum] at h
    simp only [sub_zero,ca,one_mul,inj.eq_iff,hc,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] at h
    simp only [A,B,Finset.sum_add_distrib]
    split_ifs at h ⊢ <;> omega
  · intro i k
    have h := QuaternaryPaley.correlation hF (a i) (b k)
    rw [splitSum,if_neg (sep i k)] at h
    simp only [sub_zero,ca,cb,one_mul,ba,bb,mul_neg,Finset.sum_neg_distrib] at h
    simp only [A,B,Finset.sum_sub_distrib]
    omega

/-- The new row and column fill the missing field coordinates.
The border cancels the constant term in the Gram matrix. -/
private lemma border {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {s : ℕ} (hc : Fintype.card F = 2*s+1)
    (hm : Fintype.card F % 4 = 1) :
    ∃ M N : Fin (s+1) → Fin (s+1) → ℤ,
      (∀ i j, M i j = M j i) ∧ (∀ i j, N i j = N j i) ∧
      (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1) ∧
      (∀ i j, N i j = 1 ∨ N i j = -1) ∧
      (∀ i k, (∑ j, (M i j*M k j + N i j*N k j)) =
        if i=k then 2*(s:ℤ)+1 else 0) ∧
      ∀ i k, (∑ j, (N i j*M k j - M i j*N k j)) = 0 := by
  obtain ⟨A,B,sa,sb,da,oa,ob,ra,rb,gram,cross⟩ := characterBlocks hF hc hm
  let M : Option (Fin s) → Option (Fin s) → ℤ
    | none, none => 0
    | some i, some j => A i j
    | _, _ => 1
  let N : Option (Fin s) → Option (Fin s) → ℤ
    | some i, some j => B i j
    | _, _ => -1
  let e : Fin (s+1) ≃ Option (Fin s) := Fintype.equivOfCardEq (by simp)
  have ms (i j) : M i j = M j i := by
    cases i <;> cases j <;> first | rfl | exact sa _ _
  have ns (i j) : N i j = N j i := by
    cases i <;> cases j <;> first | rfl | exact sb _ _
  have md (i) : M i i = 0 := by cases i <;> first | rfl | exact da _
  have mo (i j) (h : i ≠ j) : M i j = 1 ∨ M i j = -1 := by
    cases i <;> cases j
    · exact (h rfl).elim
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact oa _ _ (fun h' => h (congrArg some h'))
  have no (i j) : N i j = 1 ∨ N i j = -1 := by
    cases i <;> cases j <;> first | exact Or.inr rfl | exact ob _ _
  have g (i k) : (∑ j, (M i j*M k j + N i j*N k j)) =
      if i=k then 2*(s:ℤ)+1 else 0 := by
    cases i <;> cases k <;> rw [Fintype.sum_option]
    · simp [M,N]
      ring
    · simp [M,N,Finset.sum_add_distrib,ra,rb]
    · simp [M,N,Finset.sum_add_distrib,ra,rb]
    · simp [M,N,gram]
  have d (i k) : (∑ j, (N i j*M k j - M i j*N k j)) = 0 := by
    cases i <;> cases k <;> rw [Fintype.sum_option]
    · simp [M,N]
    · simp [M,N,Finset.sum_sub_distrib,ra,rb]
    · simp [M,N,Finset.sum_add_distrib,ra,rb]
    · simp [M,N,cross]
  refine ⟨fun i j => M (e i) (e j), fun i j => N (e i) (e j),
    fun i j => ms _ _, fun i j => ns _ _, fun i => md _,
    fun i j h => mo _ _ (e.injective.ne h), fun i j => no _ _, ?_, ?_⟩
  · intro i k
    rw [e.sum_comp (fun j => M (e i) j*M (e k) j + N (e i) j*N (e k) j),
      g]
    simp only [e.injective.eq_iff]
  · intro i k
    rw [e.sum_comp (fun j => N (e i) j*M (e k) j - M (e i) j*N (e k) j), d]

set_option maxHeartbeats 1000000 in
/-- Split the conference block into two sign matrices and repeat the full block. -/
private theorem completePair {n : ℕ} (M N : Fin n → Fin n → ℤ)
    (ms : ∀ i j, M i j = M j i) (ns : ∀ i j, N i j = N j i)
    (md : ∀ i, M i i = 0) (mo : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1)
    (no : ∀ i j, N i j = 1 ∨ N i j = -1)
    (g : ∀ i k, (∑ j, (M i j*M k j + N i j*N k j)) =
      if i=k then 2*(n:ℤ)-1 else 0)
    (h : ∀ i k, (∑ j, (N i j*M k j - M i j*N k j)) = 0) :
    ∃ H, IsButsonHadamard (n := 10*n) 4 H := by
  let E (i j : Fin n) : ℤ := if i = j then 1 else 0
  let T (i j : Fin n) : Fin 4 → ℤ := ![M i j + E i j, M i j - E i j, N i j, N i j]
  have right (X : Fin n → Fin n → ℤ) (i k : Fin n) :
      (∑ j, X i j * E k j) = X i k := by simp [E,mul_ite]
  have left (X : Fin n → Fin n → ℤ) (i k : Fin n) :
      (∑ j, E i j * X k j) = X k i := by simp [E,ite_mul]
  have com (i k) : (∑ j, N i j * M k j) = ∑ j, M i j * N k j :=
    sub_eq_zero.mp (by rw [← Finset.sum_sub_distrib]; exact h i k)
  apply tenfold_amicable T
  · intro i j a
    by_cases hij : i = j
    · subst j
      fin_cases a <;> simp [T,E,md,no]
    · fin_cases a <;> simp [T,E,hij,mo i j hij,no]
  · intro i k a b
    have hm := ms k i
    have hn := ns k i
    fin_cases a <;> fin_cases b <;>
      simp [T,add_mul,sub_mul,mul_add,mul_sub,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,right,left,com,hm,hn] <;> omega
  · intro i k
    have hg := g i k
    rw [Finset.sum_add_distrib] at hg
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    simp [T,add_mul,sub_mul,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,right,left]
    unfold E
    split_ifs at hg ⊢ <;> omega

/-- Unconditional order 5(q+1) from a prime power q congruent to 1 modulo 4.
For example q = 193^(21t+1) gives orders starting at 970. Since 193^21 is 1
modulo 1764, the two Paley parameters 5q+4 and 10q+9 are respectively 6 modulo 9
and 28 modulo 49. Neither is a prime power and the first is nonsquare. -/
theorem five_times_succ (p k : ℕ) (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k)
    (hm : p^k % 4 = 1) :
    ∃ M, IsButsonHadamard (n := 5*(p^k+1)) 4 M := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact ho
  have hc : Fintype.card (GaloisField p k) = p^k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  let s := (p^k-1)/2
  have he : p^k = 2*s+1 := by unfold s; omega
  obtain ⟨M,N,ms,ns,md,mo,no,g,h⟩ := border hF (hc.trans he) (hc.symm ▸ hm)
  rw [show 5*(p^k+1) = 10*(s+1) by omega]
  exact completePair M N ms ns md mo no (by
    intro i j
    rw [g]
    push_cast
    split <;> omega) h

/-- The other field input, of order (q+1)/4 for q congruent to 3 modulo 4.
A possible route is the quaternion action on the projective line. -/
def H1 : Prop :=
  ∀ n p k : ℕ, p.Prime → p ≠ 2 → 0 < k → 4 * n = p ^ k + 1 →
    ∃ T : Fin n → Fin n → Fin 4 → ℤ,
      (∀ i j a, T i j a = 1 ∨ T i j a = -1) ∧
      (∀ i k, let d (a b : Fin 4) := ∑ j, T i j a * T k j b
        d 0 1 - d 1 0 + d 2 3 - d 3 2 = 0 ∧
        d 0 2 - d 2 0 - d 1 3 + d 3 1 = 0 ∧
        d 0 3 - d 3 0 + d 1 2 - d 2 1 = 0) ∧
      ∀ i k, (∑ a, ∑ j, T i j a * T k j a) = if i = k then 4*(n:ℤ) else 0

/-- Orders left after the two field families and the general tenfold construction. -/
def H2 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m → (¬ ∃ q : ℕ, 2 * m = q * q + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = p ^ k + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = 5 * (p ^ k + 1)) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 4 * m = 5 * (p ^ k + 1)) →
    (¬ ∃ n : ℕ, m = 5 * n ∧ ∃ T : Fin n → Fin n → Fin 4 → ℤ,
      (∀ i j a, T i j a = 1 ∨ T i j a = -1) ∧
      (∀ i k, let d (a b : Fin 4) := ∑ j, T i j a * T k j b
        d 0 1 - d 1 0 + d 2 3 - d 3 2 = 0 ∧
        d 0 2 - d 2 0 - d 1 3 + d 3 1 = 0 ∧
        d 0 3 - d 3 0 + d 1 2 - d 2 1 = 0) ∧
      ∀ i k, (∑ a, ∑ j, T i j a * T k j a) = if i = k then 4*(n:ℤ) else 0) →
    let phase (k : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1.H2 := by
  classical
  intro fieldBlocks rest m hm odd nonsquare noDirect noHalf phase noPair
  by_cases h : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = 5 * (p ^ k + 1)
  · obtain ⟨p,k,hp,ho,hk,e⟩ := h
    rw [e]
    obtain ⟨t,ht⟩ := odd
    exact five_times_succ p k hp ho hk (by omega)
  by_cases g : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 4 * m = 5 * (p ^ k + 1)
  · obtain ⟨p,k,hp,ho,hk,e⟩ := g
    obtain ⟨T,s,a,b⟩ := fieldBlocks (m/5) p k hp ho hk (by omega)
    rw [show 2 * m = 10*(m/5) by omega]
    exact tenfold T s a b
  by_contra missing
  apply missing
  refine rest m hm odd nonsquare noDirect noHalf h g ?_ noPair
  rintro ⟨n,e,T,s,a,b⟩
  apply missing
  rw [show 2*m=10*n by omega]
  exact tenfold T s a b

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1_H2_R1
