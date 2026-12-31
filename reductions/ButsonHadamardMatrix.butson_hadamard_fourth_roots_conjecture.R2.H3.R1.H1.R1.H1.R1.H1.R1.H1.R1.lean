import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- The six lengths are the even branch isolated by @adavidzh.
-- Source: @dronhond's desk notes 3328726, 3331695 and 3335196
-- on half sums, differences and complementary support for odd half-lengths.
-- Related compression work: https://arxiv.org/abs/2212.10953

/-
For length 2n split each row at n and rotate the half sums and differences
by dividing by 1+I. In each real or imaginary coordinate exactly one of
the resulting entries is a sign, the other is zero. No CRT or parity
assumption on n is needed. The half sums use cyclic correlation and
the differences acquire a minus sign when a shift crosses the cut.
It suffices to check floor(n/2) shifts in each system. Conjugation
recovers the opposite shifts and the prescribed totals force shift n.
-/

open Finset Complex
namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1


/-- The normalized totals determine the one missing nonzero shift. -/
def H1 : Prop :=
  ∀ (l : ℕ) [NeZero l] (a b : Fin l → ℂ) (t : Fin l), t ≠ 0 →
    (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) →
    (∑ j, a j) = 0 → (∑ j, b j) = 1 + I →
    let P := fun s => ∑ j, (a (j+s) * star (a j) + b (j+s) * star (b j))
    (∀ s : Fin l, s ≠ 0 → s ≠ t → P s = -2) → P t = -2

/-- Search over complementary ternary coordinates. After choosing u,c
the two lower rows v,d only require a sign at each missing coordinate. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], n ∈ ({35,38,44,46,47,50} : Finset ℕ) →
    ∃ u v c d : Fin n → ℂ,
      let split := fun x y : ℂ =>
        (x.re^2 + y.re^2 = 1 ∧ x.re * y.re = 0) ∧
        (x.im^2 + y.im^2 = 1 ∧ x.im * y.im = 0)
      (∀ j, split (u j) (v j) ∧ split (c j) (d j)) ∧
      (∑ j, u j) = 0 ∧ (∑ j, c j) = 1 ∧
      ∀ s : Fin n, s ≠ 0 → 2*s.val ≤ n →
        (∑ j, (u (j+s) * star (u j) + c (j+s) * star (c j))) = -2 ∧
        (∑ j : Fin n, (if j.val + s.val < n then (1:ℂ) else -1) *
          (v (j+s) * star (v j) + d (j+s) * star (d j))) = 0

lemma locations {n : ℕ} (j s : Fin n) :
    let L := fun i : Fin n => Fin.castAdd n i
    let R := fun i : Fin n => Fin.natAdd n i
    (L j + L s = if j.val + s.val < n then L (j+s) else R (j+s)) ∧
    (R j + L s = if j.val + s.val < n then R (j+s) else L (j+s)) ∧
    L j + R s = R j + L s ∧ R j + R s = L j + L s := by
  intro L R
  have sm : j.val+s.val < n+n := by omega
  have wrap (k : ℕ) (h : n ≤ k) (b : k < n+n) : k % n = k-n := by
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  have big (k : ℕ) (h : n+n ≤ k) (b : k < n+n+(n+n)) : k % (n+n) = k-(n+n) := by
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,?_,?_,?_⟩
  · split <;> apply Fin.ext <;>
      simp only [L,R,Fin.val_add,Fin.val_castAdd,Fin.val_natAdd,Nat.mod_eq_of_lt sm]
    · rw [Nat.mod_eq_of_lt (by omega)]
    rw [wrap _ (by omega) sm]; omega
  · split <;> apply Fin.ext <;>
      simp only [L,R,Fin.val_add,Fin.val_castAdd,Fin.val_natAdd]
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [big _ (by omega) (by omega),wrap _ (by omega) sm]; omega
  · apply Fin.ext
    simp only [L,R,Fin.val_add,Fin.val_castAdd,Fin.val_natAdd]
    rw [show j.val+(n+s.val) = n+j.val+s.val by omega]
  apply Fin.ext
  simp only [L,R,Fin.val_add,Fin.val_castAdd,Fin.val_natAdd]
  rw [big _ (by omega) (by omega), Nat.mod_eq_of_lt sm]; omega

lemma root (z : ℂ) (hx : z.re^2 = 1) (hy : z.im^2 = 1) :
    ((1+I)/2 * z)^4 = 1 := by
  have x : z.re = 1 ∨ z.re = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hx : z.re^2 = (1:ℝ)^2)
  have y : z.im = 1 ∨ z.im = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hy : z.im^2 = (1:ℝ)^2)
  rw [← re_add_im z]
  rcases x with a|a <;> rcases y with b|b <;> rw [a,b] <;> norm_num <;>
    apply Complex.ext <;> norm_num [pow_succ,div_eq_mul_inv]

lemma build {n : ℕ} (u v : Fin n → ℂ)
    (h : ∀ j, ((u j).re^2 + (v j).re^2 = 1 ∧ (u j).re * (v j).re = 0) ∧
      ((u j).im^2 + (v j).im^2 = 1 ∧ (u j).im * (v j).im = 0)) :
    ∃ a : Fin (n+n) → ℂ,
      (∀ j, a (Fin.castAdd n j) = (1+I)/2 * (u j + v j)) ∧
      (∀ j, a (Fin.natAdd n j) = (1+I)/2 * (u j - v j)) ∧
      (∀ j, a j ^ 4 = 1) ∧
      (∑ j, a j) = (1+I) * ∑ j, u j := by
  let a := Fin.addCases (motive:=fun _ : Fin (n+n) => ℂ)
    (fun j => (1+I)/2 * (u j + v j)) (fun j => (1+I)/2 * (u j - v j))
  refine ⟨a, fun j => Fin.addCases_left j, fun j => Fin.addCases_right j, ?_, ?_⟩
  · intro j
    refine Fin.addCases (m:=n) (n:=n) ?_ ?_ j
    · intro k
      obtain ⟨⟨r,r'⟩,s,s'⟩ := h k
      rw [show a (Fin.castAdd n k) = _ from Fin.addCases_left k]
      apply root <;> simp only [add_re, add_im] <;> nlinarith
    · intro k
      obtain ⟨⟨r,r'⟩,s,s'⟩ := h k
      rw [show a (Fin.natAdd n k) = _ from Fin.addCases_right k]
      apply root <;> simp only [sub_re, sub_im] <;> nlinarith
  rw [Fin.sum_univ_add, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [a,Fin.addCases_left,Fin.addCases_right]
  ring

lemma fold {n : ℕ} (u v : Fin n → ℂ) (a : Fin (n+n) → ℂ)
    (hL : ∀ j, a (Fin.castAdd n j) = (1+I)/2 * (u j + v j))
    (hR : ∀ j, a (Fin.natAdd n j) = (1+I)/2 * (u j - v j)) (s : Fin n) :
    let P := fun t : Fin (n+n) => ∑ j, a (j+t) * star (a j)
    let X := ∑ j, u (j+s) * star (u j)
    let Y := ∑ j : Fin n, (if j.val + s.val < n then (1:ℂ) else -1) *
      (v (j+s) * star (v j))
    P (Fin.castAdd n s) = X+Y ∧ P (Fin.natAdd n s) = X-Y := by
  intro P X Y
  have base : ((1+I)/2) * star ((1+I)/2) = 1/2 := by
    rw [star_def]
    simp only [map_div₀,map_add,map_one,map_ofNat,conj_I]
    linear_combination -I_sq / 4
  have mult (x y : ℂ) : ((1+I)/2*x) * star ((1+I)/2*y) = (x*star y)/2 := by
    rw [star_mul]
    linear_combination x*star y*base
  dsimp only [P,X,Y]
  constructor
  · rw [Fin.sum_univ_add,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨p,q,-,-⟩ := locations j s
    rw [p,q]
    split <;> simp only [hL,hR,mult,star_add,star_sub] <;> ring
  rw [Fin.sum_univ_add,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨p,q,r,t⟩ := locations j s
  rw [r,t,p,q]
  split <;> simp only [hL,hR,mult,star_add,star_sub] <;> ring

lemma finish (fill : H1) {n : ℕ} [NeZero n] (a b : Fin (n+n) → ℂ)
    (roots : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1)
    (ha : (∑ j, a j) = 0) (hb : (∑ j, b j) = 1+I)
    (ok : ∀ s : Fin n, s ≠ 0 → 2*s.val ≤ n →
      let P := fun t : Fin (n+n) => ∑ j, (a (j+t) * star (a j) + b (j+t) * star (b j))
      P (Fin.castAdd n s) = -2 ∧ P (Fin.natAdd n s) = -2) :
    ∀ i k : Fin (n+n), i ≠ k →
      (∑ j, (a (j+i) * star (a (j+k)) + b (j+i) * star (b (j+k)))) = -2 := by
  let P := fun t : Fin (n+n) => ∑ j, (a (j+t) * star (a j) + b (j+t) * star (b j))
  have symm (t : Fin (n+n)) : P t = star (P (-t)) := by
    simp only [P,star_def,map_sum,map_add,map_mul,starRingEnd_self_apply]
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun j => ?_
    simp [mul_comm]
  let m := Fin.natAdd n (0 : Fin n)
  have hn := NeZero.ne n
  have hm : m ≠ 0 := by simp [m,Fin.ext_iff,hn]
  have except (t : Fin (n+n)) (h : t ≠ 0) (h' : t ≠ m) : P t = -2 := by
    obtain ⟨s,e⟩ : ∃ s : Fin n, t = Fin.castAdd n s ∨ t = Fin.natAdd n s := by
      by_cases small : t.val < n
      · exact ⟨⟨t.val,small⟩,Or.inl (Fin.ext rfl)⟩
      exact ⟨⟨t.val-n,by omega⟩,Or.inr (Fin.ext (by rw [Fin.val_natAdd]; dsimp; omega))⟩
    have ne : s ≠ 0 := by
      rintro rfl
      rcases e with e|e
      · exact h (e.trans (Fin.ext rfl))
      exact h' e
    by_cases small : 2*s.val ≤ n
    · rcases e with rfl|rfl
      · exact (ok s ne small).1
      exact (ok s ne small).2
    have small' : 2*(-s).val ≤ n := by simp only [Fin.val_neg]; split <;> omega
    obtain ⟨p,q⟩ := ok (-s) (neg_ne_zero.mpr ne) small'
    have nz : s.val ≠ 0 := fun h => ne (Fin.ext h)
    have neg : P (-t) = -2 := by
      rcases e with rfl|rfl
      · rw [show -(Fin.castAdd n s) = Fin.natAdd n (-s) by
          apply Fin.ext
          simp only [Fin.val_neg, Fin.val_castAdd, Fin.val_natAdd]
          split_ifs <;> omega]
        exact q
      rw [show -(Fin.natAdd n s) = Fin.castAdd n (-s) by
        apply Fin.ext
        simp only [Fin.val_neg, Fin.val_castAdd, Fin.val_natAdd]
        split_ifs <;> omega]
      exact p
    rw [symm,neg]
    simp
  intro i k ne
  calc
    _ = P (i-k) := by
      refine Fintype.sum_equiv (Equiv.addRight k) _ _ fun j => ?_
      change _ = a (j+k+(i-k))*star (a (j+k)) + b (j+k+(i-k))*star (b (j+k))
      rw [show j+k+(i-k) = j+i by abel]
    _ = -2 := by
      by_cases e : i-k = m
      · rw [e]
        exact fill _ a b m hm roots ha hb except
      exact except _ (sub_ne_zero.mpr ne) e

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro fill search l even _ allowed
  obtain ⟨n,rfl⟩ : ∃ n, l = n+n := ⟨l/2, by omega⟩
  simp only [mem_insert,mem_singleton] at allowed
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u,v,c,d,split,hu,hc,shifts⟩ :=
    search n (by simp only [mem_insert,mem_singleton]; omega)
  obtain ⟨a,al,ar,aa,sa⟩ := build u v (fun j => (split j).1)
  obtain ⟨b,bl,br,bb,sb⟩ := build c d (fun j => (split j).2)
  rw [hu,mul_zero] at sa
  rw [hc,mul_one] at sb
  refine ⟨a,b,fun j => ⟨aa j,bb j⟩,sa,sb,finish fill a b (fun j => ⟨aa j,bb j⟩) sa sb ?_⟩
  intro s ne small P
  obtain ⟨x,y⟩ := shifts s ne small
  simp only [sum_add_distrib] at x
  simp only [mul_add,sum_add_distrib] at y
  obtain ⟨p,q⟩ := fold u v a al ar s
  obtain ⟨r,t⟩ := fold c d b bl br s
  dsimp only at p q r t
  unfold P
  constructor
  · rw [sum_add_distrib,p,r]
    linear_combination x+y
  rw [sum_add_distrib,q,t]
  linear_combination x-y

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
