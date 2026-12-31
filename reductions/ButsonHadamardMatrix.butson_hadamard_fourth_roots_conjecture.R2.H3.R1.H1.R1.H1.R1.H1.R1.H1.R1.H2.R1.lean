import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/404087
-- Background: https://arxiv.org/abs/2212.10953
-- Kronecker substitution: https://arxiv.org/abs/0712.4046
/-
A row gives two integer pairs modulo 512^n-1 and 512^n+1.
Use forward and reversed powers of 512 so that an exponent records a
difference of positions. Reducing the exponent across n inserts either
+1 (upper row) or -1 (lower row). A table entry differs from its target
by at most 4n+(2n+1) <= 301, so H1 detects every mismatch.
-/

open Finset
namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- No spurious match modulo either 512^n−1 or 512^n+1.
The coefficients here are differences from the prescribed table. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (e : ℤ), (e = 1 ∨ e = -1) →
    ∀ f : Fin n → ℤ, (∀ s, |f s| ≤ 301) →
      (512^n-e) ∣ (∑ s, f s * 512^s.val) → ∀ s, f s = 0

/-- An integer matching problem. A row is four sign-or-zero channels, the
two upper channels and their respective complements. Compare two rows by
two residue pairs, with no correlation indexed by shifts in the search. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], n ∈ ({35,38,44,46,47,50} : Finset ℕ) →
    ∃ a b c d p q r t : Fin n → ℤ,
      let D := fun x y : Fin n → ℤ =>
        (∑ i, x i * 512^i.val) * (∑ j, y j * 512^(n-j.val))
      let R := fun x y : Fin n → ℤ => D x x + D y y
      let J := fun x y : Fin n → ℤ => D y x - D x y
      let T := fun s : Fin n => if s = 0 then 2*(n:ℤ)-1 else -2
      (∀ j, |a j| + |p j| = 1 ∧ |b j| + |q j| = 1 ∧
        |c j| + |r j| = 1 ∧ |d j| + |t j| = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 0 ∧ (∑ j, c j) = 1 ∧ (∑ j, d j) = 0 ∧
      (R a b + R c d ≡ ∑ s, T s * 512^s.val [ZMOD 512^n-1]) ∧
      (J a b + J c d ≡ 0 [ZMOD 512^n-1]) ∧
      (-(R p q + R r t) ≡ 2*(n:ℤ)+1 [ZMOD 512^n+1]) ∧
      (-(J p q + J r t) ≡ 0 [ZMOD 512^n+1])

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma shift (e : ℤ) (he : e = 1 ∨ e = -1) (j s : Fin n) :
    e * 512^((j+s).val + (n-j.val)) ≡
      (if j.val + s.val < n then 1 else e) * 512^s.val [ZMOD 512^n-e] := by
  rw [Fin.val_add]
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h, show j.val+s.val+(n-j.val) = n+s.val by omega,
      pow_add, ← mul_assoc]
    have base : (512:ℤ)^n ≡ e [ZMOD 512^n-e] := by
      symm
      exact Int.modEq_iff_dvd.mpr (dvd_refl _)
    have ee : e * e = 1 := by rcases he with rfl|rfl <;> decide
    have t := (Int.ModEq.refl e).mul base
    rw [ee] at t
    exact t.mul (Int.ModEq.refl _)
  rename_i h
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
    show j.val+s.val-n+(n-j.val) = s.val by omega]

lemma packed (e : ℤ) (he : e = 1 ∨ e = -1) (x y : Fin n → ℤ) :
    e * ((∑ i, x i * 512^i.val) * (∑ j, y j * 512^(n-j.val))) ≡
      ∑ s : Fin n, (∑ j : Fin n, (if j.val+s.val < n then 1 else e) *
        (x (j+s) * y j)) * 512^s.val [ZMOD 512^n-e] := by
  calc
    _ = ∑ s : Fin n, ∑ j : Fin n,
          e * 512^((j+s).val+(n-j.val)) * (x (j+s) * y j) := by
      rw [mul_sum, mul_sum, sum_comm (s := (univ : Finset (Fin n))) (f :=
        fun s j => e * 512^((j+s).val+(n-j.val)) * (x (j+s) * y j))]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul, mul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.addLeft j) _ _ ?_
      intro s
      rw [show (Equiv.addLeft j) s = j+s by rfl, pow_add]
      ring
    _ ≡ _ [ZMOD 512^n-e] := by
      refine Int.ModEq.sum fun s _ => ?_
      rw [sum_mul]
      refine Int.ModEq.sum fun j _ => ?_
      apply ((shift e he j s).mul (Int.ModEq.refl _)).trans
      rw [mul_right_comm]

lemma read_table (fill : H1) (e : ℤ) (he : e = 1 ∨ e = -1)
    (F T : Fin n → ℤ) (small : ∀ s, |F s| ≤ 200) (limit : ∀ s, |T s| ≤ 101)
    (matchKey : (∑ s, F s * 512^s.val) ≡ ∑ s, T s * 512^s.val [ZMOD 512^n-e]) :
    ∀ s, F s = T s := by
  have sm : ∀ s, |T s - F s| ≤ 301 := by
    intro s
    exact (abs_sub _ _).trans (by linarith [small s, limit s])
  have dv := Int.modEq_iff_dvd.mp matchKey
  rw [← sum_sub_distrib] at dv
  simp only [← sub_mul] at dv
  intro s
  exact (sub_eq_zero.mp (fill n e he (fun i => T i - F i) sm dv s)).symm

omit [NeZero n] in
lemma small_dot (hn : n ≤ 50) (e : ℤ) (he : e = 1 ∨ e = -1)
    (x y : Fin n → ℤ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (s : Fin n) :
    |∑ j : Fin n, (if j.val+s.val < n then 1 else e) * (x (j+s) * y j)| ≤ 50 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : Fin n, (1:ℤ) := by
      refine sum_le_sum fun j _ => ?_
      have ht : |if j.val+s.val < n then 1 else e| = 1 := by
        rcases he with rfl|rfl <;> split <;> decide
      rw [abs_mul, ht, one_mul, abs_mul]
      exact (mul_le_mul (hx _) (hy _) (abs_nonneg _) (by decide)).trans (by decide)
    _ ≤ 50 := by simpa using hn

lemma paired (fill : H1) (hn : n ≤ 50) (e : ℤ) (he : e = 1 ∨ e = -1)
    (a b c d : Fin n → ℤ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (hc : ∀ i, |c i| ≤ 1) (hd : ∀ i, |d i| ≤ 1)
    (T : Fin n → ℤ) (lim : ∀ s, |T s| ≤ 101) :
    let D := fun x y : Fin n → ℤ =>
      (∑ i, x i * 512^i.val) * (∑ j, y j * 512^(n-j.val))
    let Z := fun (x y : Fin n → ℤ) (j : Fin n) => Complex.mk (x j) (y j)
    (e * (D a a + D b b + (D c c + D d d)) ≡
      ∑ s, T s * 512^s.val [ZMOD 512^n-e]) →
    (e * (D b a - D a b + (D d c - D c d)) ≡ 0 [ZMOD 512^n-e]) →
    ∀ s : Fin n, (∑ j : Fin n, ((if j.val+s.val < n then 1 else e : ℤ) : ℂ) *
      (Z a b (j+s) * star (Z a b j) + Z c d (j+s) * star (Z c d j))) = T s := by
  intro D Z real imag
  let V := fun (x y : Fin n → ℤ) (s : Fin n) =>
    ∑ j : Fin n, (if j.val+s.val < n then 1 else e) * (x (j+s) * y j)
  let A := fun s => V a a s + V b b s + (V c c s + V d d s)
  let B := fun s => V b a s - V a b s + (V d c s - V c d s)
  have short (x y : Fin n → ℤ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
      (s : Fin n) : -50 ≤ V x y s ∧ V x y s ≤ 50 :=
    abs_le.mp (small_dot hn e he x y hx hy s)
  have key (x y : Fin n → ℤ) :
      e * D x y ≡ ∑ s, V x y s * 512^s.val [ZMOD 512^n-e] := packed e he x y
  have re : ∀ s, A s = T s := by
    refine read_table fill e he A T ?_ lim ?_
    · intro s
      have u := short a a ha ha s
      have v := short b b hb hb s
      have w := short c c hc hc s
      have x := short d d hd hd s
      unfold A
      rw [abs_le]
      omega
    have q := ((key a a).add (key b b)).add ((key c c).add (key d d))
    simp only [A, add_mul, sum_add_distrib]
    simp only [mul_add] at real
    exact q.symm.trans real
  have im : ∀ s, B s = 0 := by
    refine read_table fill e he B (fun _ => 0) ?_ (by intro; decide) ?_
    · intro s
      have u := short b a hb ha s
      have v := short a b ha hb s
      have w := short d c hd hc s
      have x := short c d hc hd s
      unfold B
      rw [abs_le]
      omega
    have q := ((key b a).sub (key a b)).add ((key d c).sub (key c d))
    simp only [B, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, zero_mul, sum_const_zero]
    simp only [mul_add,mul_sub] at imag
    exact q.symm.trans imag
  intro s
  apply Complex.ext
  · rw [← re s]
    simp only [A,V, Complex.re_sum, Z, Complex.mul_re, Complex.add_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im,
      Int.cast_add, Int.cast_sum, Int.cast_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  · rw [Complex.intCast_im, ← Int.cast_zero (R:=ℝ), ← im s]
    simp only [B,V, Complex.im_sum, Z, Complex.mul_im, Complex.add_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.intCast_re, Complex.intCast_im,
      Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_mul,
      ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

omit [NeZero n] in
lemma total (a b : Fin n → ℤ) :
    (∑ j, Complex.mk (a j) (b j)) = Complex.mk (∑ j, a j : ℤ) (∑ j, b j : ℤ) := by
  apply Complex.ext <;> simp [Complex.re_sum,Complex.im_sum]

lemma coord (x y : ℤ) (h : |x| + |y| = 1) :
    (x:ℝ)^2 + (y:ℝ)^2 = 1 ∧ (x:ℝ) * (y:ℝ) = 0 := by
  have H : (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ ((x = 1 ∨ x = -1) ∧ y = 0) := by
    simp only [abs_eq_max_neg] at h
    omega
  rcases H with ⟨rfl,rfl|rfl⟩|⟨rfl|rfl,rfl⟩ <;> norm_num

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro fill search n _ allowed
  have hn : n ≤ 50 := by simp only [mem_insert,mem_singleton] at allowed; omega
  obtain ⟨a,b,c,d,p,q,r,t,mask,sa,sb,sc,sd,topR,topI,botR,botI⟩ := search n allowed
  let Z := fun (x y : Fin n → ℤ) (j : Fin n) => Complex.mk (x j) (y j)
  refine ⟨Z a b,Z p q,Z c d,Z r t,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨A,B,C,D⟩ := mask j
    exact ⟨⟨coord _ _ A,coord _ _ B⟩,⟨coord _ _ C,coord _ _ D⟩⟩
  · unfold Z
    rw [total,sa,sb]
    apply Complex.ext <;> simp
  · unfold Z
    rw [total,sc,sd]
    apply Complex.ext <;> simp
  have small (i : Fin n) : |a i| ≤ 1 ∧ |b i| ≤ 1 ∧ |c i| ≤ 1 ∧ |d i| ≤ 1 ∧
      |p i| ≤ 1 ∧ |q i| ≤ 1 ∧ |r i| ≤ 1 ∧ |t i| ≤ 1 := by
    obtain ⟨A,B,C,D⟩ := mask i
    exact ⟨by linarith [abs_nonneg (p i)],by linarith [abs_nonneg (q i)],
      by linarith [abs_nonneg (r i)],by linarith [abs_nonneg (t i)],
      by linarith [abs_nonneg (a i)],by linarith [abs_nonneg (b i)],
      by linarith [abs_nonneg (c i)],by linarith [abs_nonneg (d i)]⟩
  let U := fun s : Fin n => if s = 0 then 2*(n:ℤ)-1 else -2
  let L := fun s : Fin n => if s = 0 then 2*(n:ℤ)+1 else 0
  have u := paired fill hn 1 (.inl rfl) a b c d
    (fun i => (small i).1) (fun i => (small i).2.1)
    (fun i => (small i).2.2.1) (fun i => (small i).2.2.2.1)
    U (by intro j; unfold U; split <;> rw [abs_le] <;> omega)
    (by simpa only [one_mul] using topR) (by simpa only [one_mul] using topI)
  have l := paired fill hn (-1) (.inr rfl) p q r t
    (fun i => (small i).2.2.2.2.1) (fun i => (small i).2.2.2.2.2.1)
    (fun i => (small i).2.2.2.2.2.2.1) (fun i => (small i).2.2.2.2.2.2.2)
    L (by intro j; unfold L; split <;> rw [abs_le] <;> omega)
    (by
      have lsum : (∑ s, L s * 512^s.val) = 2*(n:ℤ)+1 := by
        rw [sum_eq_single_of_mem 0 (mem_univ _)]
        · simp [L]
        intro i _ ne
        simp [L,ne]
      rw [lsum]
      simpa only [neg_one_mul, sub_neg_eq_add] using botR)
    (by simpa only [neg_one_mul, sub_neg_eq_add] using botI)
  intro s ne _
  constructor
  · simpa [U,ne,Z] using u s
  simpa [L,ne,Z,Int.cast_ite] using l s

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
