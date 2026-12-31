import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-
Exterior algebra model from the triple relation. Put N(y) = M(y) + i M(y J). Then N(y) N(z) = - N(z) N(y) and
N(y) N*(z) N(w) + N(w) N*(z) N(y) = 4 h(y,z) N(w) + 4 h(w,z) N(y). In a unitary basis the matrices a_i = N(g_i)/2 and
b_i = N*(g_i)/2 give commuting idempotents s_i = b_i a_i. The relation [b_i a_j, b_j a_i] = s_i - s_j makes the trace of a
product of s_i depend only on the number of factors. With trace s_i = 6, size 21 and a common kernel vector,
only the exact types of size 0 and 3 occur. Thus a_i a_j = 0, so N(y) N(z) = 0, and the real parts give the claim.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2

open scoped BigOperators Matrix

abbrev MC := Matrix (Fin 21) (Fin 21) ℂ

/-- an idempotent matrix has a natural number as trace -/
theorem idem_nat (P : MC) (h : P * P = P) : ∃ n : ℕ, P.trace = n := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  rw [Matrix.trace_toLin'_eq] at h2
  exact ⟨_, h2⟩
theorem idem_zero (P : MC) (h : P * P = P) (h0 : P.trace = 0) : P = 0 := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero h1 (by rw [Matrix.trace_toLin'_eq, h0])
  exact Matrix.toLin'.map_eq_zero_iff.1 this

/-- five anticommuting nilpotent matrices with the triple relations of exterior multiplications -/
structure Gr (a b : Fin 5 → MC) (p : MC) : Prop where
  aa : ∀ i j, a i * a j = -(a j * a i)
  bb : ∀ i j, b i * b j = -(b j * b i)
  aba : ∀ i j k, a i * b j * a k + a k * b j * a i = (if i = j then (1:ℂ) else 0) • a k + (if j = k then (1:ℂ) else 0) • a i
  bab : ∀ i j k, b i * a j * b k + b k * a j * b i = (if i = j then (1:ℂ) else 0) • b k + (if j = k then (1:ℂ) else 0) • b i
  at' : ∀ i, (a i).transpose = a i
  bt : ∀ i, (b i).transpose = b i
  tr6 : ∀ i, (b i * a i).trace = 6
  pp : p * p = p
  ptr : p.trace = 1
  ap : ∀ i, a i * p = 0
  bp : ∀ i, b i * p = 0
  pa : ∀ i, p * a i = 0
  pb : ∀ i, p * b i = 0

namespace Gr
variable {a b : Fin 5 → MC} {p : MC}

theorem perm (h : Gr a b p) (g : Equiv.Perm (Fin 5)) : Gr (a ∘ g) (b ∘ g) p where
  aa i j := h.aa _ _
  bb i j := h.bb _ _
  aba i j k := by simpa [g.injective.eq_iff] using h.aba (g i) (g j) (g k)
  bab i j k := by simpa [g.injective.eq_iff] using h.bab (g i) (g j) (g k)
  at' i := h.at' _
  bt i := h.bt _
  tr6 i := h.tr6 _
  pp := h.pp
  ptr := h.ptr
  ap i := h.ap _
  bp i := h.bp _
  pa i := h.pa _
  pb i := h.pb _

theorem a2 (h : Gr a b p) (i : Fin 5) : a i * a i = 0 := by
  have h1 := h.aa i i
  have h2 : (2:ℂ) • (a i * a i) = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
theorem b2 (h : Gr a b p) (i : Fin 5) : b i * b i = 0 := by
  have h1 := h.bb i i
  have h2 : (2:ℂ) • (b i * b i) = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; simp
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
theorem aba1 (h : Gr a b p) (i : Fin 5) : a i * b i * a i = a i := by
  have := h.aba i i i
  simp only [if_true, one_smul, ← two_smul ℂ] at this
  exact smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0) this
theorem bab1 (h : Gr a b p) (i : Fin 5) : b i * a i * b i = b i := by
  have := h.bab i i i
  simp only [if_true, one_smul, ← two_smul ℂ] at this
  exact smul_right_injective _ (two_ne_zero : (2:ℂ) ≠ 0) this

theorem gl (h : Gr a b p) (i j k l : Fin 5) : (b i * a j) * (b k * a l) - (b k * a l) * (b i * a j) =
    (if j = k then (1:ℂ) else 0) • (b i * a l) - (if i = l then (1:ℂ) else 0) • (b k * a j) := by
  have h1 := congrArg (fun X => b i * X) (h.aba j k l)
  have h2 := congrArg (fun X => X * a j) (h.bab k l i)
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc] at h1 h2
  simp only [← mul_assoc]
  have e1 := eq_sub_of_add_eq h1
  have e2 := eq_sub_of_add_eq h2
  rw [e1, e2]
  have : (if l = i then (1:ℂ) else 0) = if i = l then (1:ℂ) else 0 := by simp [eq_comm]
  rw [this]
  by_cases hk : k = l <;> simp [hk] <;> abel

theorem cs (h : Gr a b p) (i j k : Fin 5) (hi : k ≠ i) (hj : k ≠ j) : Commute (b i * a j) (b k * a k) := by
  have := h.gl i j k k
  rw [if_neg (Ne.symm hj), if_neg (Ne.symm hi), zero_smul, zero_smul, sub_zero] at this
  exact sub_eq_zero.1 this
theorem ss (h : Gr a b p) (i j : Fin 5) : Commute (b i * a i) (b j * a j) := by
  by_cases hij : j = i
  · subst hij; exact Commute.refl _
  · exact h.cs i i j hij hij
theorem sid (h : Gr a b p) (i : Fin 5) : (b i * a i) * (b i * a i) = b i * a i := by
  rw [← mul_assoc, h.bab1]

theorem swap (h : Gr a b p) (i j : Fin 5) (hij : i ≠ j) (L R : MC)
    (c1 : Commute (b i * a j) (R * L)) (c2 : Commute (b j * a i) (R * L)) :
    (L * (b i * a i) * R).trace = (L * (b j * a j) * R).trace := by
  have e := h.gl i j j i
  rw [if_pos rfl, if_pos rfl, one_smul, one_smul] at e
  have t : ((b i * a i - b j * a j) * (R * L)).trace = 0 := by
    rw [← e, sub_mul, Matrix.trace_sub, mul_assoc, c2.eq, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, sub_self]
  rw [sub_mul, Matrix.trace_sub] at t
  have r : ∀ X : MC, (L * X * R).trace = (X * (R * L)).trace := by
    intro X; rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  rw [r, r]; exact sub_eq_zero.1 t

/-- a_j maps the part with s_k = 0 to the part with t_k = 1 -/
theorem flow (h : Gr a b p) (j k : Fin 5) (hjk : k ≠ j) : a j * (1 - b k * a k) = (a k * b k) * a j := by
  have := h.aba k k j
  rw [if_pos rfl, if_neg hjk, zero_smul, add_zero, one_smul] at this
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_iff_eq_add]; exact this.symm
theorem flow' (h : Gr a b p) (j k : Fin 5) (hjk : k ≠ j) : a j * (b k * a k) = (1 - a k * b k) * a j := by
  have := h.flow j k hjk
  rw [sub_mul, one_mul, ← this]; noncomm_ring
end Gr

theorem id5 (x0 x1 x2 x3 x4 : MC) (h0 : x0 * x0 = x0) (h1 : x1 * x1 = x1) (h2 : x2 * x2 = x2) (h3 : x3 * x3 = x3)
    (h4 : x4 * x4 = x4) (c01 : Commute x0 x1) (c02 : Commute x0 x2) (c03 : Commute x0 x3) (c04 : Commute x0 x4)
    (c12 : Commute x1 x2) (c13 : Commute x1 x3) (c14 : Commute x1 x4) (c23 : Commute x2 x3) (c24 : Commute x2 x4)
    (c34 : Commute x3 x4) : (x0 * x1 * x2 * x3 * x4) * (x0 * x1 * x2 * x3 * x4) = x0 * x1 * x2 * x3 * x4 := by
  have i1 : IsIdempotentElem (x0 * x1) := IsIdempotentElem.mul_of_commute c01 h0 h1
  have i2 : IsIdempotentElem (x0 * x1 * x2) := IsIdempotentElem.mul_of_commute (c02.mul_left c12) i1 h2
  have i3 : IsIdempotentElem (x0 * x1 * x2 * x3) :=
    IsIdempotentElem.mul_of_commute ((c03.mul_left c13).mul_left c23) i2 h3
  exact IsIdempotentElem.mul_of_commute (((c04.mul_left c14).mul_left c24).mul_left c34) i3 h4

theorem rev4 (a b c d : MC) (ab : Commute a b) (ac : Commute a c) (ad : Commute a d) (bc : Commute b c)
    (bd : Commute b d) (cd : Commute c d) : a * b * c * d = d * c * b * a := by
  rw [((ad.mul_left bd).mul_left cd).eq, (ac.mul_left bc).eq, ab.eq]
  simp only [mul_assoc]

namespace Gr
variable {a b : Fin 5 → MC} {p : MC}

set_option maxHeartbeats 1600000 in
theorem count (h : Gr a b p) : (b 0 * a 0 * (b 1 * a 1) * (b 2 * a 2) * (b 3 * a 3) = 0) ∧
    (b 0 * a 0 * (b 1 * a 1) * (1 - b 2 * a 2) * (1 - b 3 * a 3) * (1 - b 4 * a 4) = 0) ∧
    (b 0 * a 0 * (1 - b 1 * a 1) * (1 - b 2 * a 2) * (1 - b 3 * a 3) * (1 - b 4 * a 4) = 0) := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 5 → MC, ∀ i, s i = b i * a i := ⟨_, fun _ => rfl⟩
  have hc : ∀ i j, Commute (s i) (s j) := fun i j => by rw [hs, hs]; exact h.ss i j
  have hi : ∀ i, s i * s i = s i := fun i => by rw [hs]; exact h.sid i
  have hi' : ∀ i, (1 - s i) * (1 - s i) = 1 - s i := fun i => by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hi]; abel
  have CS : ∀ i j k : Fin 5, k ≠ i → k ≠ j → Commute (b i * a j) (s k) := fun i j k h1 h2 => by
    rw [hs]; exact h.cs i j k h1 h2
  have SW : ∀ i j : Fin 5, i ≠ j → ∀ L R : MC, Commute (b i * a j) (R * L) → Commute (b j * a i) (R * L) →
      (L * s i * R).trace = (L * s j * R).trace := fun i j hij L R c1 c2 => by
    rw [hs, hs]; exact h.swap i j hij L R c1 c2
  have t1 : (s 1).trace = (s 0).trace := by
    have h1 := SW 1 0 (by decide) 1 1 ((Commute.one_right _).mul_right (Commute.one_right _)) ((Commute.one_right _).mul_right (Commute.one_right _))
    simp only [one_mul, mul_one] at h1
    exact h1
  have t2 : (s 2).trace = (s 0).trace := by
    have h1 := SW 2 1 (by decide) 1 1 ((Commute.one_right _).mul_right (Commute.one_right _)) ((Commute.one_right _).mul_right (Commute.one_right _))
    simp only [one_mul, mul_one] at h1
    exact h1.trans t1
  have t3 : (s 3).trace = (s 0).trace := by
    have h1 := SW 3 2 (by decide) 1 1 ((Commute.one_right _).mul_right (Commute.one_right _)) ((Commute.one_right _).mul_right (Commute.one_right _))
    simp only [one_mul, mul_one] at h1
    exact h1.trans t2
  have t4 : (s 4).trace = (s 0).trace := by
    have h1 := SW 4 3 (by decide) 1 1 ((Commute.one_right _).mul_right (Commute.one_right _)) ((Commute.one_right _).mul_right (Commute.one_right _))
    simp only [one_mul, mul_one] at h1
    exact h1.trans t3
  have t02 : (s 0 * s 2).trace = (s 0 * s 1).trace := by
    have h1 := SW 2 1 (by decide) (s 0) 1 ((Commute.one_right _).mul_right (CS 2 1 0 (by decide) (by decide))) ((Commute.one_right _).mul_right (CS 1 2 0 (by decide) (by decide)))
    simp only [mul_one] at h1
    exact h1
  have t03 : (s 0 * s 3).trace = (s 0 * s 1).trace := by
    have h1 := SW 3 2 (by decide) (s 0) 1 ((Commute.one_right _).mul_right (CS 3 2 0 (by decide) (by decide))) ((Commute.one_right _).mul_right (CS 2 3 0 (by decide) (by decide)))
    simp only [mul_one] at h1
    exact h1.trans t02
  have t12 : (s 1 * s 2).trace = (s 0 * s 1).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 2) ((CS 1 0 2 (by decide) (by decide)).mul_right (Commute.one_right _)) ((CS 0 1 2 (by decide) (by decide)).mul_right (Commute.one_right _))
    simp only [one_mul] at h1
    exact h1.trans t02
  have t04 : (s 0 * s 4).trace = (s 0 * s 1).trace := by
    have h1 := SW 4 3 (by decide) (s 0) 1 ((Commute.one_right _).mul_right (CS 4 3 0 (by decide) (by decide))) ((Commute.one_right _).mul_right (CS 3 4 0 (by decide) (by decide)))
    simp only [mul_one] at h1
    exact h1.trans t03
  have t13 : (s 1 * s 3).trace = (s 0 * s 1).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 3) ((CS 1 0 3 (by decide) (by decide)).mul_right (Commute.one_right _)) ((CS 0 1 3 (by decide) (by decide)).mul_right (Commute.one_right _))
    simp only [one_mul] at h1
    exact h1.trans t03
  have t14 : (s 1 * s 4).trace = (s 0 * s 1).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 4) ((CS 1 0 4 (by decide) (by decide)).mul_right (Commute.one_right _)) ((CS 0 1 4 (by decide) (by decide)).mul_right (Commute.one_right _))
    simp only [one_mul] at h1
    exact h1.trans t04
  have t23 : (s 2 * s 3).trace = (s 0 * s 1).trace := by
    have h1 := SW 2 1 (by decide) 1 (s 3) ((CS 2 1 3 (by decide) (by decide)).mul_right (Commute.one_right _)) ((CS 1 2 3 (by decide) (by decide)).mul_right (Commute.one_right _))
    simp only [one_mul] at h1
    exact h1.trans t13
  have t24 : (s 2 * s 4).trace = (s 0 * s 1).trace := by
    have h1 := SW 2 1 (by decide) 1 (s 4) ((CS 2 1 4 (by decide) (by decide)).mul_right (Commute.one_right _)) ((CS 1 2 4 (by decide) (by decide)).mul_right (Commute.one_right _))
    simp only [one_mul] at h1
    exact h1.trans t14
  have t34 : (s 3 * s 4).trace = (s 0 * s 1).trace := by
    have h1 := SW 3 2 (by decide) 1 (s 4) ((CS 3 2 4 (by decide) (by decide)).mul_right (Commute.one_right _)) ((CS 2 3 4 (by decide) (by decide)).mul_right (Commute.one_right _))
    simp only [one_mul] at h1
    exact h1.trans t24
  have t013 : (s 0 * s 1 * s 3).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 3 2 (by decide) (s 0 * s 1) 1 ((Commute.one_right _).mul_right ((CS 3 2 0 (by decide) (by decide)).mul_right (CS 3 2 1 (by decide) (by decide)))) ((Commute.one_right _).mul_right ((CS 2 3 0 (by decide) (by decide)).mul_right (CS 2 3 1 (by decide) (by decide))))
    simp only [mul_one] at h1
    exact h1
  have t014 : (s 0 * s 1 * s 4).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 4 3 (by decide) (s 0 * s 1) 1 ((Commute.one_right _).mul_right ((CS 4 3 0 (by decide) (by decide)).mul_right (CS 4 3 1 (by decide) (by decide)))) ((Commute.one_right _).mul_right ((CS 3 4 0 (by decide) (by decide)).mul_right (CS 3 4 1 (by decide) (by decide))))
    simp only [mul_one] at h1
    exact h1.trans t013
  have t023 : (s 0 * s 2 * s 3).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 2 1 (by decide) (s 0) (s 3) ((CS 2 1 3 (by decide) (by decide)).mul_right (CS 2 1 0 (by decide) (by decide))) ((CS 1 2 3 (by decide) (by decide)).mul_right (CS 1 2 0 (by decide) (by decide)))
    exact h1.trans t013
  have t024 : (s 0 * s 2 * s 4).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 2 1 (by decide) (s 0) (s 4) ((CS 2 1 4 (by decide) (by decide)).mul_right (CS 2 1 0 (by decide) (by decide))) ((CS 1 2 4 (by decide) (by decide)).mul_right (CS 1 2 0 (by decide) (by decide)))
    exact h1.trans t014
  have t123 : (s 1 * s 2 * s 3).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 2 * s 3) (((CS 1 0 2 (by decide) (by decide)).mul_right (CS 1 0 3 (by decide) (by decide))).mul_right (Commute.one_right _)) (((CS 0 1 2 (by decide) (by decide)).mul_right (CS 0 1 3 (by decide) (by decide))).mul_right (Commute.one_right _))
    simp only [one_mul, ← mul_assoc] at h1
    exact h1.trans t023
  have t034 : (s 0 * s 3 * s 4).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 3 2 (by decide) (s 0) (s 4) ((CS 3 2 4 (by decide) (by decide)).mul_right (CS 3 2 0 (by decide) (by decide))) ((CS 2 3 4 (by decide) (by decide)).mul_right (CS 2 3 0 (by decide) (by decide)))
    exact h1.trans t024
  have t124 : (s 1 * s 2 * s 4).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 2 * s 4) (((CS 1 0 2 (by decide) (by decide)).mul_right (CS 1 0 4 (by decide) (by decide))).mul_right (Commute.one_right _)) (((CS 0 1 2 (by decide) (by decide)).mul_right (CS 0 1 4 (by decide) (by decide))).mul_right (Commute.one_right _))
    simp only [one_mul, ← mul_assoc] at h1
    exact h1.trans t024
  have t134 : (s 1 * s 3 * s 4).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 3 * s 4) (((CS 1 0 3 (by decide) (by decide)).mul_right (CS 1 0 4 (by decide) (by decide))).mul_right (Commute.one_right _)) (((CS 0 1 3 (by decide) (by decide)).mul_right (CS 0 1 4 (by decide) (by decide))).mul_right (Commute.one_right _))
    simp only [one_mul, ← mul_assoc] at h1
    exact h1.trans t034
  have t234 : (s 2 * s 3 * s 4).trace = (s 0 * s 1 * s 2).trace := by
    have h1 := SW 2 1 (by decide) 1 (s 3 * s 4) (((CS 2 1 3 (by decide) (by decide)).mul_right (CS 2 1 4 (by decide) (by decide))).mul_right (Commute.one_right _)) (((CS 1 2 3 (by decide) (by decide)).mul_right (CS 1 2 4 (by decide) (by decide))).mul_right (Commute.one_right _))
    simp only [one_mul, ← mul_assoc] at h1
    exact h1.trans t134
  have t0124 : (s 0 * s 1 * s 2 * s 4).trace = (s 0 * s 1 * s 2 * s 3).trace := by
    have h1 := SW 4 3 (by decide) (s 0 * s 1 * s 2) 1 ((Commute.one_right _).mul_right (((CS 4 3 0 (by decide) (by decide)).mul_right (CS 4 3 1 (by decide) (by decide))).mul_right (CS 4 3 2 (by decide) (by decide)))) ((Commute.one_right _).mul_right (((CS 3 4 0 (by decide) (by decide)).mul_right (CS 3 4 1 (by decide) (by decide))).mul_right (CS 3 4 2 (by decide) (by decide))))
    simp only [mul_one] at h1
    exact h1
  have t0134 : (s 0 * s 1 * s 3 * s 4).trace = (s 0 * s 1 * s 2 * s 3).trace := by
    have h1 := SW 3 2 (by decide) (s 0 * s 1) (s 4) ((CS 3 2 4 (by decide) (by decide)).mul_right ((CS 3 2 0 (by decide) (by decide)).mul_right (CS 3 2 1 (by decide) (by decide)))) ((CS 2 3 4 (by decide) (by decide)).mul_right ((CS 2 3 0 (by decide) (by decide)).mul_right (CS 2 3 1 (by decide) (by decide))))
    exact h1.trans t0124
  have t0234 : (s 0 * s 2 * s 3 * s 4).trace = (s 0 * s 1 * s 2 * s 3).trace := by
    have h1 := SW 2 1 (by decide) (s 0) (s 3 * s 4) (((CS 2 1 3 (by decide) (by decide)).mul_right (CS 2 1 4 (by decide) (by decide))).mul_right (CS 2 1 0 (by decide) (by decide))) (((CS 1 2 3 (by decide) (by decide)).mul_right (CS 1 2 4 (by decide) (by decide))).mul_right (CS 1 2 0 (by decide) (by decide)))
    simp only [← mul_assoc] at h1
    exact h1.trans t0134
  have t1234 : (s 1 * s 2 * s 3 * s 4).trace = (s 0 * s 1 * s 2 * s 3).trace := by
    have h1 := SW 1 0 (by decide) 1 (s 2 * s 3 * s 4) ((((CS 1 0 2 (by decide) (by decide)).mul_right (CS 1 0 3 (by decide) (by decide))).mul_right (CS 1 0 4 (by decide) (by decide))).mul_right (Commute.one_right _)) ((((CS 0 1 2 (by decide) (by decide)).mul_right (CS 0 1 3 (by decide) (by decide))).mul_right (CS 0 1 4 (by decide) (by decide))).mul_right (Commute.one_right _))
    simp only [one_mul, ← mul_assoc] at h1
    exact h1.trans t0234
  have T1 : (s 0).trace = 6 := by rw [hs]; exact h.tr6 0
  obtain ⟨σ2, T2⟩ : ∃ x, (s 0 * s 1).trace = x := ⟨_, rfl⟩
  obtain ⟨σ3, T3⟩ : ∃ x, (s 0 * s 1 * s 2).trace = x := ⟨_, rfl⟩
  obtain ⟨σ4, T4⟩ : ∃ x, (s 0 * s 1 * s 2 * s 3).trace = x := ⟨_, rfl⟩
  obtain ⟨σ5, T5⟩ : ∃ x, (s 0 * s 1 * s 2 * s 3 * s 4).trace = x := ⟨_, rfl⟩
  have i0 := id5 _ _ _ _ _ (hi' 0) (hi' 1) (hi' 2) (hi' 3) (hi' 4) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 0 1))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 0 2))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 0 3))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 0 4))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 1 2))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 1 3))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 1 4))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 2 3))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 2 4))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 3 4)))
  have v0 : ((1 - s 0) * (1 - s 1) * (1 - s 2) * (1 - s 3) * (1 - s 4)).trace = 21 - 30 + 10 * σ2 - 10 * σ3 + 5 * σ4 - σ5 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Matrix.trace_sub, t1, t2, t3, t4, t02, t03, t04, t12, t13, t14, t23, t24, t34, t013, t014, t023, t024, t034, t123, t124, t134, t234, t0124, t0134, t0234, t1234, T1, T2, T3, T4, T5, Matrix.trace_one, Fintype.card_fin]
    try (push_cast; ring)
  have i1 := id5 _ _ _ _ _ (hi 0) (hi' 1) (hi' 2) (hi' 3) (hi' 4) ((Commute.one_right _).sub_right (hc 0 1)) ((Commute.one_right _).sub_right (hc 0 2)) ((Commute.one_right _).sub_right (hc 0 3)) ((Commute.one_right _).sub_right (hc 0 4)) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 1 2))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 1 3))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 1 4))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 2 3))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 2 4))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 3 4)))
  have v1 : (s 0 * (1 - s 1) * (1 - s 2) * (1 - s 3) * (1 - s 4)).trace = 6 - 4 * σ2 + 6 * σ3 - 4 * σ4 + σ5 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Matrix.trace_sub, t1, t2, t3, t4, t02, t03, t04, t12, t13, t14, t23, t24, t34, t013, t014, t023, t024, t034, t123, t124, t134, t234, t0124, t0134, t0234, t1234, T1, T2, T3, T4, T5, Matrix.trace_one, Fintype.card_fin]
    try (push_cast; ring)
  have i2 := id5 _ _ _ _ _ (hi 0) (hi 1) (hi' 2) (hi' 3) (hi' 4) (hc 0 1) ((Commute.one_right _).sub_right (hc 0 2)) ((Commute.one_right _).sub_right (hc 0 3)) ((Commute.one_right _).sub_right (hc 0 4)) ((Commute.one_right _).sub_right (hc 1 2)) ((Commute.one_right _).sub_right (hc 1 3)) ((Commute.one_right _).sub_right (hc 1 4)) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 2 3))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 2 4))) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 3 4)))
  have v2 : (s 0 * s 1 * (1 - s 2) * (1 - s 3) * (1 - s 4)).trace = σ2 - 3 * σ3 + 3 * σ4 - σ5 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Matrix.trace_sub, t1, t2, t3, t4, t02, t03, t04, t12, t13, t14, t23, t24, t34, t013, t014, t023, t024, t034, t123, t124, t134, t234, t0124, t0134, t0234, t1234, T1, T2, T3, T4, T5, Matrix.trace_one, Fintype.card_fin]
    try (push_cast; ring)
  have i3 := id5 _ _ _ _ _ (hi 0) (hi 1) (hi 2) (hi' 3) (hi' 4) (hc 0 1) (hc 0 2) ((Commute.one_right _).sub_right (hc 0 3)) ((Commute.one_right _).sub_right (hc 0 4)) (hc 1 2) ((Commute.one_right _).sub_right (hc 1 3)) ((Commute.one_right _).sub_right (hc 1 4)) ((Commute.one_right _).sub_right (hc 2 3)) ((Commute.one_right _).sub_right (hc 2 4)) ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc 3 4)))
  have v3 : (s 0 * s 1 * s 2 * (1 - s 3) * (1 - s 4)).trace = σ3 - 2 * σ4 + σ5 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Matrix.trace_sub, t1, t2, t3, t4, t02, t03, t04, t12, t13, t14, t23, t24, t34, t013, t014, t023, t024, t034, t123, t124, t134, t234, t0124, t0134, t0234, t1234, T1, T2, T3, T4, T5, Matrix.trace_one, Fintype.card_fin]
    try (push_cast; ring)
  have i4 := id5 _ _ _ _ _ (hi 0) (hi 1) (hi 2) (hi 3) (hi' 4) (hc 0 1) (hc 0 2) (hc 0 3) ((Commute.one_right _).sub_right (hc 0 4)) (hc 1 2) (hc 1 3) ((Commute.one_right _).sub_right (hc 1 4)) (hc 2 3) ((Commute.one_right _).sub_right (hc 2 4)) ((Commute.one_right _).sub_right (hc 3 4))
  have v4 : (s 0 * s 1 * s 2 * s 3 * (1 - s 4)).trace = σ4 - σ5 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Matrix.trace_sub, t1, t2, t3, t4, t02, t03, t04, t12, t13, t14, t23, t24, t34, t013, t014, t023, t024, t034, t123, t124, t134, t234, t0124, t0134, t0234, t1234, T1, T2, T3, T4, T5, Matrix.trace_one, Fintype.card_fin]
    try (push_cast; ring)
  have i5 := id5 _ _ _ _ _ (hi 0) (hi 1) (hi 2) (hi 3) (hi 4) (hc 0 1) (hc 0 2) (hc 0 3) (hc 0 4) (hc 1 2) (hc 1 3) (hc 1 4) (hc 2 3) (hc 2 4) (hc 3 4)

  have i4' : (s 0 * s 1 * s 2 * s 3) * (s 0 * s 1 * s 2 * s 3) = s 0 * s 1 * s 2 * s 3 := by
    have j1 : IsIdempotentElem (s 0 * s 1) := IsIdempotentElem.mul_of_commute (hc 0 1) (hi 0) (hi 1)
    have j2 : IsIdempotentElem (s 0 * s 1 * s 2) :=
      IsIdempotentElem.mul_of_commute ((hc 0 2).mul_left (hc 1 2)) j1 (hi 2)
    exact IsIdempotentElem.mul_of_commute (((hc 0 3).mul_left (hc 1 3)).mul_left (hc 2 3)) j2 (hi 3)
  have st : ∀ i, (a i * b i) = (s i).transpose := fun i => by rw [hs, Matrix.transpose_mul, h.at', h.bt]
  have tT : ∀ X : MC, X.transpose.trace = X.trace := fun X => Matrix.trace_transpose X
  have F : ∀ j k, k ≠ j → a j * (1 - s k) = (s k).transpose * a j := fun j k hh => by
    rw [← st, hs]; exact h.flow j k hh
  have F' : ∀ j k, k ≠ j → a j * s k = (1 - s k).transpose * a j := fun j k hh => by
    rw [Matrix.transpose_sub, Matrix.transpose_one, ← st, hs]; exact h.flow' j k hh
  have hd : ∀ i j, Commute (1 - s i) (s j) := fun i j => (Commute.one_left _).sub_left (hc i j)
  have w1 : (s 0 * (1 - s 1) * (1 - s 2) * (1 - s 3) * (1 - s 4)).trace = σ5 := by
    have e : s 0 * (1 - s 1) * (1 - s 2) * (1 - s 3) * (1 - s 4) =
        b 0 * ((s 4 * s 3 * s 2 * s 1).transpose * a 0) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
      have e1 : a 0 * (1 - s 1) * (1 - s 2) * (1 - s 3) * (1 - s 4) =
          (s 1).transpose * ((s 2).transpose * ((s 3).transpose * (s 4).transpose)) * a 0 := by
        rw [F 0 1 (by decide), mul_assoc _ (a 0), F 0 2 (by decide)]
        rw [← mul_assoc, mul_assoc _ (a 0), F 0 3 (by decide)]
        rw [← mul_assoc, mul_assoc _ (a 0), F 0 4 (by decide)]
        simp only [mul_assoc]
      rw [← e1, hs 0]; simp only [mul_assoc]
    rw [e, Matrix.trace_mul_comm, mul_assoc _ (a 0) (b 0), st, ← Matrix.transpose_mul, tT, ← T5,
      rev4 _ _ _ _ (hc 4 3) (hc 4 2) (hc 4 1) (hc 3 2) (hc 3 1) (hc 2 1)]
    try simp only [mul_assoc]
  have w2 : (s 0 * s 1 * (1 - s 2) * (1 - s 3) * (1 - s 4)).trace = σ4 - σ5 := by
    have e : s 0 * s 1 * (1 - s 2) * (1 - s 3) * (1 - s 4) =
        b 0 * ((s 4 * s 3 * s 2 * (1 - s 1)).transpose * a 0) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
      have e1 : a 0 * s 1 * (1 - s 2) * (1 - s 3) * (1 - s 4) =
          (1 - s 1).transpose * ((s 2).transpose * ((s 3).transpose * (s 4).transpose)) * a 0 := by
        rw [F' 0 1 (by decide), mul_assoc _ (a 0), F 0 2 (by decide)]
        rw [← mul_assoc, mul_assoc _ (a 0), F 0 3 (by decide)]
        rw [← mul_assoc, mul_assoc _ (a 0), F 0 4 (by decide)]
        simp only [mul_assoc]
      rw [← e1, hs 0]; simp only [mul_assoc]
    rw [e, Matrix.trace_mul_comm, mul_assoc _ (a 0) (b 0), st, ← Matrix.transpose_mul, tT,
      rev4 _ _ _ _ (hc 4 3) (hc 4 2) (hd 1 4).symm (hc 3 2) (hd 1 3).symm (hd 1 2).symm]
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Matrix.trace_sub, t0234, T4, T5]
  obtain ⟨n0, m0⟩ := idem_nat _ i0
  obtain ⟨n3, m3⟩ := idem_nat _ i3
  obtain ⟨n4, m4⟩ := idem_nat _ i4
  obtain ⟨n5, m5⟩ := idem_nat _ i5
  have r1 := v1.symm.trans w1
  have r2 := v2.symm.trans w2
  rw [v0] at m0
  rw [v3] at m3
  rw [v4] at m4
  rw [T5] at m5
  have q1 : 6 = 2 * n5 + 8 * n4 + 6 * n3 := by
    have : (6:ℂ) = 2 * n5 + 8 * n4 + 6 * n3 := by
      linear_combination r1 + 4 * r2 + 6 * m3 + 8 * m4 + 2 * m5
    exact_mod_cast this
  have q2 : 21 = n0 + 6 * n5 + 15 * n4 + 10 * n3 := by
    have : (21:ℂ) = n0 + 6 * n5 + 15 * n4 + 10 * n3 := by
      linear_combination m0 + 5 * r1 + 10 * r2 + 10 * m3 + 15 * m4 + 6 * m5
    exact_mod_cast this
  -- the idempotent E - P - p
  have q3 : ∃ m : ℕ, n0 = m + n5 + 1 := by
    obtain ⟨E, hE⟩ : ∃ E, E = (1 - s 0) * (1 - s 1) * (1 - s 2) * (1 - s 3) * (1 - s 4) := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = s 0 * s 1 * s 2 * s 3 * s 4 := ⟨_, rfl⟩
    have st0 : ∀ i, s i * (s i).transpose = 0 := fun i => by
      rw [← st, hs, mul_assoc, ← mul_assoc (a i), h.a2, zero_mul, mul_zero]
    have ts0 : ∀ i, (s i).transpose * s i = 0 := fun i => by
      rw [← st, hs, mul_assoc, ← mul_assoc (b i), h.b2 i, zero_mul, mul_zero]
    have Sl : ∀ i, ∃ X, S = X * s i ∧ S = s i * X := by
      intro i
      have hcl : ∀ i, Commute (s i) S := fun i => by
        rw [hS]; exact ((((hc i 0).mul_right (hc i 1)).mul_right (hc i 2)).mul_right (hc i 3)).mul_right (hc i 4)
      have : s i * S = S := by
        have k0 : s 0 * S = S := by rw [hS]; simp only [← mul_assoc, hi]
        have k4 : S * s 4 = S := by rw [hS, mul_assoc _ (s 4), hi]
        have k1 : s 1 * S = S := by
          rw [hS, (hc 0 1).eq]; simp only [← mul_assoc, hi]
        have k2 : s 2 * S = S := by
          rw [hS, ((hc 0 2).mul_left (hc 1 2)).eq]; simp only [← mul_assoc, hi]
        have k3 : s 3 * S = S := by
          rw [hS, (((hc 0 3).mul_left (hc 1 3)).mul_left (hc 2 3)).eq]; simp only [← mul_assoc, hi]
        fin_cases i
        exacts [k0, k1, k2, k3, (hcl 4).eq.trans k4]
      exact ⟨S, by rw [← (hcl i).eq, this], this.symm⟩
    have sP : ∀ i, s i * S.transpose = 0 := fun i => by
      obtain ⟨X, e1, -⟩ := Sl i
      rw [e1, Matrix.transpose_mul, ← mul_assoc, st0, zero_mul]
    have Ps : ∀ i, S.transpose * s i = 0 := fun i => by
      obtain ⟨X, -, e1⟩ := Sl i
      rw [e1, Matrix.transpose_mul, mul_assoc, ts0, mul_zero]
    have sp : ∀ i, s i * p = 0 := fun i => by rw [hs, mul_assoc, h.ap, mul_zero]
    have ps : ∀ i, p * s i = 0 := fun i => by rw [hs, ← mul_assoc, h.pb, zero_mul]
    have dP : ∀ i, (1 - s i) * S.transpose = S.transpose := fun i => by rw [sub_mul, sP, one_mul, sub_zero]
    have Pd : ∀ i, S.transpose * (1 - s i) = S.transpose := fun i => by rw [mul_sub, Ps, mul_one, sub_zero]
    have dp' : ∀ i, (1 - s i) * p = p := fun i => by rw [sub_mul, sp, one_mul, sub_zero]
    have pd : ∀ i, p * (1 - s i) = p := fun i => by rw [mul_sub, ps, mul_one, sub_zero]
    have EP : E * S.transpose = S.transpose := by rw [hE]; simp only [mul_assoc, dP]
    have PE : S.transpose * E = S.transpose := by rw [hE]; simp only [← mul_assoc, Pd]
    have Ep : E * p = p := by rw [hE]; simp only [mul_assoc, dp']
    have pE : p * E = p := by rw [hE]; simp only [← mul_assoc, pd]
    have Sp : S.transpose * p = 0 := by
      have : p * E * S.transpose = p * S.transpose := by rw [pE]
      rw [← dp' 0, ← mul_assoc, Pd]
      obtain ⟨X, -, e1⟩ := Sl 0
      rw [e1, Matrix.transpose_mul, ← st, mul_assoc, mul_assoc, h.bp, mul_zero, mul_zero]
    have pS : p * S.transpose = 0 := by
      obtain ⟨X, e1, -⟩ := Sl 0
      rw [e1, Matrix.transpose_mul, ← st, ← mul_assoc, ← mul_assoc, h.pa, zero_mul, zero_mul]
    have EE : E * E = E := by rw [hE]; exact i0
    have PP : S.transpose * S.transpose = S.transpose := by rw [← Matrix.transpose_mul, hS, i5]
    obtain ⟨m, hm⟩ := idem_nat (E - S.transpose - p) (by
      simp only [mul_sub, sub_mul, EE, EP, PE, Ep, pE, PP, Sp, pS, h.pp]; abel)
    refine ⟨m, ?_⟩
    rw [Matrix.trace_sub, Matrix.trace_sub, tT, h.ptr, hE, v0, hS, T5, m0, m5] at hm
    have : (n0:ℂ) = m + n5 + 1 := by linear_combination hm
    exact_mod_cast this
  obtain ⟨m, q3⟩ := q3
  have z4 : n4 = 0 := by omega
  have z5 : n5 = 0 := by omega
  simp only [← hs]
  refine ⟨idem_zero _ i4' ?_, idem_zero _ i2 ?_, idem_zero _ i1 ?_⟩
  · rw [T4]; rw [z4] at m4; rw [z5] at m5; push_cast at m4 m5; linear_combination m4 + m5
  · rw [w2]; rw [z4] at m4; push_cast at m4; exact m4
  · rw [w1]; rw [z5] at m5; push_cast at m5; exact m5

theorem F3 (h : Gr a b p) (i : Fin 5) : a i * a 0 * (b 0 * a 0) * (b 1 * a 1) * (b 2 * a 2) = 0 := by
  obtain ⟨-, c2, c1⟩ := (h.perm (Equiv.swap 0 2 * Equiv.swap 0 1)).count
  have d1 := (h.perm (Equiv.swap 0 2)).count.2.2
  have c4 := h.count.1
  have c4' := (h.perm (Equiv.swap 3 4)).count.1
  replace c2 : b 1 * a 1 * (b 2 * a 2) * (1 - b 0 * a 0) * (1 - b 3 * a 3) * (1 - b 4 * a 4) = 0 := c2
  replace c1 : b 1 * a 1 * (1 - b 2 * a 2) * (1 - b 0 * a 0) * (1 - b 3 * a 3) * (1 - b 4 * a 4) = 0 := c1
  replace d1 : b 2 * a 2 * (1 - b 1 * a 1) * (1 - b 0 * a 0) * (1 - b 3 * a 3) * (1 - b 4 * a 4) = 0 := d1
  replace c4' : b 0 * a 0 * (b 1 * a 1) * (b 2 * a 2) * (b 4 * a 4) = 0 := c4'
  have hc := h.ss
  have hi := h.sid
  have F := h.flow 0
  have ba : ∀ i, a i * (b i * a i) = a i := fun i => by rw [← mul_assoc, h.aba1]
  have s0a : b 0 * a 0 * a 0 = 0 := by rw [mul_assoc, h.a2, mul_zero]
  have stz : ∀ k, (b k * a k) * (a k * b k) = 0 := fun k => by
    rw [mul_assoc, ← mul_assoc (a k), h.a2, zero_mul, mul_zero]
  obtain ⟨s, hs⟩ : ∃ s : Fin 5 → MC, ∀ i, b i * a i = s i := ⟨_, fun _ => rfl⟩
  simp only [hs] at *
  obtain ⟨X, hX⟩ : ∃ X, X = s 0 * s 1 * s 2 * (1 - s 3) * (1 - s 4) := ⟨_, rfl⟩
  have hc' : ∀ i j, Commute (s i) (1 - s j) := fun i j => (Commute.one_right _).sub_right (hc i j)
  have hd : ∀ i, s i * (1 - s i) = 0 := fun i => by rw [mul_sub, mul_one, hi, sub_self]
  have x4 : s 4 * X = 0 := by
    rw [hX, ← mul_assoc, ((((hc 4 0).mul_right (hc 4 1)).mul_right (hc 4 2)).mul_right (hc' 4 3)).eq,
      mul_assoc, hd, mul_zero]
  have x3 : s 3 * X = 0 := by
    rw [hX, ← mul_assoc, ← mul_assoc, (((hc 3 0).mul_right (hc 3 1)).mul_right (hc 3 2)).eq,
      mul_assoc _ (s 3), hd, mul_zero, zero_mul]
  have kill : ∀ k, k ≠ 0 → s k * X = 0 → s k * (a 0 * X) = 0 := by
    intro k hk hx
    have e : a 0 * X = a 0 * (1 - s k) * X := by rw [mul_assoc, sub_mul, hx, one_mul, sub_zero]
    rw [e, F k hk, ← mul_assoc, ← mul_assoc, stz, zero_mul, zero_mul]
  obtain ⟨z, hz⟩ : ∃ z, z = a 0 * X := ⟨_, rfl⟩
  have z0 : s 0 * z = 0 := by rw [hz, ← mul_assoc, s0a, zero_mul]
  have z3 : s 3 * z = 0 := by rw [hz]; exact kill 3 (by decide) x3
  have z4 : s 4 * z = 0 := by rw [hz]; exact kill 4 (by decide) x4
  have y0 : (1 - s 0) * z = z := by rw [sub_mul, z0, one_mul, sub_zero]
  have y3 : (1 - s 3) * z = z := by rw [sub_mul, z3, one_mul, sub_zero]
  have y4 : (1 - s 4) * z = z := by rw [sub_mul, z4, one_mul, sub_zero]
  have k12 : s 1 * (s 2 * z) = 0 := by
    have := congrArg (fun Y => Y * z) c2
    simpa only [mul_assoc, y0, y3, y4, zero_mul] using this
  have z1 : s 1 * z = 0 := by
    have := congrArg (fun Y => Y * z) c1
    simp only [mul_assoc, y0, y3, y4, zero_mul] at this
    simpa only [sub_mul, one_mul, mul_sub, k12, sub_zero] using this
  have z2 : s 2 * z = 0 := by
    have := congrArg (fun Y => Y * z) d1
    simp only [mul_assoc, y0, y3, y4, zero_mul] at this
    simpa only [sub_mul, one_mul, mul_sub, z1, mul_zero, sub_zero] using this
  have za : s i * z = 0 := by
    fin_cases i
    exacts [z0, z1, z2, z3, z4]
  have fin1 : a i * z = 0 := by rw [← ba i, mul_assoc, za, mul_zero]
  have X' : X = s 0 * s 1 * s 2 := by
    rw [hX]; simp only [mul_sub, mul_one, sub_mul, c4, c4', zero_mul, sub_zero]
  rw [hz, X'] at fin1
  simpa only [mul_assoc] using fin1

theorem permval : ∀ j k : Fin 5, j ≠ 0 → k ≠ 0 → j ≠ k →
    (Equiv.swap 1 j * Equiv.swap 2 (Equiv.swap 1 j k)) 0 = 0 ∧
    (Equiv.swap 1 j * Equiv.swap 2 (Equiv.swap 1 j k)) 1 = j ∧
    (Equiv.swap 1 j * Equiv.swap 2 (Equiv.swap 1 j k)) 2 = k := by decide

theorem F3' (h : Gr a b p) (i j k : Fin 5) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    a i * a 0 * (b 0 * a 0) * (b j * a j) * (b k * a k) = 0 := by
  obtain ⟨e0, e1, e2⟩ := permval j k hj hk hjk
  have := (h.perm (Equiv.swap 1 j * Equiv.swap 2 (Equiv.swap 1 j k))).F3
    ((Equiv.swap 1 j * Equiv.swap 2 (Equiv.swap 1 j k)).symm i)
  simp only [Function.comp, e0, e1, e2, Equiv.apply_symm_apply] at this
  exact this

theorem F2 (h : Gr a b p) (i : Fin 5) : a i * a 0 * (b 0 * a 0) * (b 1 * a 1) = 0 := by
  have h1 := congrArg (fun Y => a i * a 0 * Y) h.count.2.1
  have h2 := h.F3' i
  obtain ⟨s, hs⟩ : ∃ s : Fin 5 → MC, ∀ i, b i * a i = s i := ⟨_, fun _ => rfl⟩
  simp only [hs] at *
  simpa only [mul_sub, mul_one, sub_mul, ← mul_assoc, h2 1 2 (by decide) (by decide) (by decide),
    h2 1 3 (by decide) (by decide) (by decide), h2 1 4 (by decide) (by decide) (by decide), zero_mul,
    sub_zero, mul_zero] using h1

theorem F2' (h : Gr a b p) (i j : Fin 5) (hj : j ≠ 0) : a i * a 0 * (b 0 * a 0) * (b j * a j) = 0 := by
  have := (h.perm (Equiv.swap 1 j)).F2 ((Equiv.swap 1 j).symm i)
  have e0 : Equiv.swap 1 j 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm
  simp only [Function.comp, e0, Equiv.swap_apply_left, Equiv.apply_symm_apply] at this
  exact this

theorem F1 (h : Gr a b p) (i : Fin 5) : a i * a 0 = 0 := by
  have h1 := congrArg (fun Y => a i * a 0 * Y) h.count.2.2
  have h2 := h.F2' i
  have h3 : a i * a 0 * (b 0 * a 0) = a i * a 0 := by rw [mul_assoc, ← mul_assoc (a 0), h.aba1]
  obtain ⟨s, hs⟩ : ∃ s : Fin 5 → MC, ∀ i, b i * a i = s i := ⟨_, fun _ => rfl⟩
  simp only [hs] at *
  rw [← h3]
  simpa only [mul_sub, mul_one, sub_mul, ← mul_assoc, h2 1 (by decide), h2 2 (by decide), h2 3 (by decide),
    h2 4 (by decide), zero_mul, sub_zero, mul_zero] using h1

theorem all0 (h : Gr a b p) (i j : Fin 5) : a i * a j = 0 := by
  have := (h.perm (Equiv.swap 0 j)).F1 ((Equiv.swap 0 j).symm i)
  simp only [Function.comp, Equiv.swap_apply_left, Equiv.apply_symm_apply] at this
  exact this
end Gr
theorem next (u : Fin 8 → Fin 10 → ℝ) : ∃ x : Fin 10 → ℝ, x ⬝ᵥ x = 1 ∧ ∀ k, u k ⬝ᵥ x = 0 := by
  let W : Matrix (Fin 10) (Fin 10) ℝ := fun i => if h : (i:ℕ) < 8 then u ⟨i, h⟩ else 0
  have hd : W.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (9 : Fin 10) (fun j => by simp [W])
  obtain ⟨x, hx, hW⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hp : 0 < x ⬝ᵥ x := by
    have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hx
  have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹ • x, ?_, fun k => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := Real.mul_self_sqrt hp.le
    field_simp
    nlinarith [this]
  · have h1 := congrFun hW ⟨k, by omega⟩
    have h2 : W ⟨k, by omega⟩ = u k := by simp [W]
    rw [Matrix.mulVec, h2] at h1
    rw [dotProduct_smul, h1]; simp

/-- a unitary basis of (R^10, J) -/
theorem basis (J : Matrix (Fin 10) (Fin 10) ℝ) (hJ : J.transpose = -J) :
    ∃ g : Fin 5 → Fin 10 → ℝ, (∀ i j, g i ⬝ᵥ g j = if i = j then 1 else 0) ∧ ∀ i j, g i ⬝ᵥ (g j ᵥ* J) = 0 := by
  have sk : ∀ x y : Fin 10 → ℝ, x ⬝ᵥ (y ᵥ* J) = -((x ᵥ* J) ⬝ᵥ y) := fun x y => by
    rw [← Matrix.mulVec_transpose J y, hJ, Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec]
  have sk0 : ∀ x : Fin 10 → ℝ, x ⬝ᵥ (x ᵥ* J) = 0 := fun x => by
    have := sk x x; rw [dotProduct_comm (x ᵥ* J)] at this; linarith
  obtain ⟨g0, n0, -⟩ := next (fun _ => 0)
  obtain ⟨g1, n1, o1⟩ := next ![g0, g0 ᵥ* J, 0, 0, 0, 0, 0, 0]
  obtain ⟨g2, n2, o2⟩ := next ![g0, g0 ᵥ* J, g1, g1 ᵥ* J, 0, 0, 0, 0]
  obtain ⟨g3, n3, o3⟩ := next ![g0, g0 ᵥ* J, g1, g1 ᵥ* J, g2, g2 ᵥ* J, 0, 0]
  obtain ⟨g4, n4, o4⟩ := next ![g0, g0 ᵥ* J, g1, g1 ᵥ* J, g2, g2 ᵥ* J, g3, g3 ᵥ* J]
  have a10 : g0 ⬝ᵥ g1 = 0 := o1 0
  have b10 : (g0 ᵥ* J) ⬝ᵥ g1 = 0 := o1 1
  have a20 : g0 ⬝ᵥ g2 = 0 := o2 0
  have b20 : (g0 ᵥ* J) ⬝ᵥ g2 = 0 := o2 1
  have a21 : g1 ⬝ᵥ g2 = 0 := o2 2
  have b21 : (g1 ᵥ* J) ⬝ᵥ g2 = 0 := o2 3
  have a30 : g0 ⬝ᵥ g3 = 0 := o3 0
  have b30 : (g0 ᵥ* J) ⬝ᵥ g3 = 0 := o3 1
  have a31 : g1 ⬝ᵥ g3 = 0 := o3 2
  have b31 : (g1 ᵥ* J) ⬝ᵥ g3 = 0 := o3 3
  have a32 : g2 ⬝ᵥ g3 = 0 := o3 4
  have b32 : (g2 ᵥ* J) ⬝ᵥ g3 = 0 := o3 5
  have a40 : g0 ⬝ᵥ g4 = 0 := o4 0
  have b40 : (g0 ᵥ* J) ⬝ᵥ g4 = 0 := o4 1
  have a41 : g1 ⬝ᵥ g4 = 0 := o4 2
  have b41 : (g1 ᵥ* J) ⬝ᵥ g4 = 0 := o4 3
  have a42 : g2 ⬝ᵥ g4 = 0 := o4 4
  have b42 : (g2 ᵥ* J) ⬝ᵥ g4 = 0 := o4 5
  have a43 : g3 ⬝ᵥ g4 = 0 := o4 6
  have b43 : (g3 ᵥ* J) ⬝ᵥ g4 = 0 := o4 7
  have A : ∀ i j : Fin 5, i < j → (![g0, g1, g2, g3, g4] i) ⬝ᵥ (![g0, g1, g2, g3, g4] j) = 0 ∧
      ((![g0, g1, g2, g3, g4] i) ᵥ* J) ⬝ᵥ (![g0, g1, g2, g3, g4] j) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | (constructor <;> assumption)
  have N : ∀ i : Fin 5, (![g0, g1, g2, g3, g4] i) ⬝ᵥ (![g0, g1, g2, g3, g4] i) = 1 := by
    intro i; fin_cases i <;> assumption
  refine ⟨![g0, g1, g2, g3, g4], fun i j => ?_, fun i j => ?_⟩
  · rcases lt_trichotomy i j with h | h | h
    · rw [if_neg h.ne, (A i j h).1]
    · rw [if_pos h, h, N]
    · rw [if_neg h.ne', dotProduct_comm, (A j i h).1]
  · rcases lt_trichotomy i j with h | h | h
    · rw [sk, (A i j h).2, neg_zero]
    · rw [h, sk0]
    · rw [dotProduct_comm, (A j i h).2]

section
variable (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ)

def Mm (y : Fin 10 → ℝ) : Matrix (Fin 21) (Fin 21) ℝ := ∑ s, y s • A s
theorem Mm_add (y z : Fin 10 → ℝ) : Mm A (y + z) = Mm A y + Mm A z := by
  simp only [Mm, Pi.add_apply, add_smul, Finset.sum_add_distrib]
theorem Mm_smul (c : ℝ) (y : Fin 10 → ℝ) : Mm A (c • y) = c • Mm A y := by
  simp only [Mm, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
noncomputable def cx (X : Matrix (Fin 21) (Fin 21) ℝ) : MC := X.map (algebraMap ℝ ℂ)
theorem cx_mul (X Y : Matrix (Fin 21) (Fin 21) ℝ) : cx (X * Y) = cx X * cx Y := Matrix.map_mul
theorem cx_add (X Y : Matrix (Fin 21) (Fin 21) ℝ) : cx (X + Y) = cx X + cx Y := by ext i j; simp [cx]
theorem cx_neg (X : Matrix (Fin 21) (Fin 21) ℝ) : cx (-X) = -cx X := by ext i j; simp [cx]
theorem cx_sub (X Y : Matrix (Fin 21) (Fin 21) ℝ) : cx (X - Y) = cx X - cx Y := by ext i j; simp [cx]
theorem cx_smul (c : ℝ) (X : Matrix (Fin 21) (Fin 21) ℝ) : cx (c • X) = (c:ℂ) • cx X := by ext i j; simp [cx]
theorem cx_tr (X : Matrix (Fin 21) (Fin 21) ℝ) : (cx X).trace = (X.trace : ℂ) := by simp [cx, Matrix.trace]
theorem cx_zero : cx 0 = 0 := by ext i j; simp [cx]
theorem cx_T (X : Matrix (Fin 21) (Fin 21) ℝ) : (cx X).transpose = cx X.transpose := rfl
theorem cx_split (X Y : Matrix (Fin 21) (Fin 21) ℝ) (h : cx X + Complex.I • cx Y = 0) : X = 0 ∧ Y = 0 := by
  constructor
  · ext i j; have := congrArg Complex.re (congrFun (congrFun h i) j); simpa [cx] using this
  · ext i j; have := congrArg Complex.im (congrFun (congrFun h i) j); simpa [cx] using this

/-- N(y) = M(y) + c M(y J), used for c = I and c = -I -/
noncomputable def Nn (c : ℂ) (y : Fin 10 → ℝ) : MC := cx (Mm A y) + c • cx (Mm A (y ᵥ* J))
theorem Nn_add (c : ℂ) (y z : Fin 10 → ℝ) : Nn A J c (y + z) = Nn A J c y + Nn A J c z := by
  simp only [Nn, Matrix.add_vecMul, Mm_add, cx_add, smul_add]; abel
theorem Nn_smul (c : ℂ) (r : ℝ) (y : Fin 10 → ℝ) : Nn A J c (r • y) = (r:ℂ) • Nn A J c y := by
  simp only [Nn, Matrix.smul_vecMul, Mm_smul, cx_smul, smul_add]; rw [smul_comm c]
end

structure Hy (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 21 → ℝ) : Prop where
  sy : ∀ s, (A s).transpose = A s
  cu : ∀ y, Mm A y * Mm A y * Mm A y = (y ⬝ᵥ y) • Mm A y
  tr : ∀ y, (Mm A y * Mm A y).trace = 12 * (y ⬝ᵥ y)
  ee : e ⬝ᵥ e = 1
  Ae : ∀ s, A s *ᵥ e = 0
  Js : J.transpose = -J
  JJ : J * J = -1
  ac : ∀ y, Mm A y * Mm A (y ᵥ* J) + Mm A (y ᵥ* J) * Mm A y = 0
  sq : ∀ y, Mm A (y ᵥ* J) * Mm A (y ᵥ* J) = Mm A y * Mm A y

namespace Hy
variable {A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ} {J : Matrix (Fin 10) (Fin 10) ℝ} {e : Fin 21 → ℝ}

theorem sk (h : Hy A J e) (x y : Fin 10 → ℝ) : x ⬝ᵥ (y ᵥ* J) = -((x ᵥ* J) ⬝ᵥ y) := by
  rw [← Matrix.mulVec_transpose J y, h.Js, Matrix.neg_mulVec, dotProduct_neg, Matrix.dotProduct_mulVec]
theorem JJv (h : Hy A J e) (y : Fin 10 → ℝ) : (y ᵥ* J) ᵥ* J = -y := by
  rw [Matrix.vecMul_vecMul, h.JJ, Matrix.vecMul_neg, Matrix.vecMul_one]
theorem iso (h : Hy A J e) (x y : Fin 10 → ℝ) : (x ᵥ* J) ⬝ᵥ (y ᵥ* J) = x ⬝ᵥ y := by
  rw [h.sk, h.JJv, neg_dotProduct, neg_neg]

theorem Nsq (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y : Fin 10 → ℝ) : Nn A J c y * Nn A J c y = 0 := by
  have h1 := congrArg cx (h.ac y)
  have h2 := congrArg cx (h.sq y)
  simp only [cx_add, cx_mul, cx_zero] at h1 h2
  have : Nn A J c y * Nn A J c y = cx (Mm A y) * cx (Mm A y) + (c * c) • (cx (Mm A (y ᵥ* J)) * cx (Mm A (y ᵥ* J))) +
      c • (cx (Mm A y) * cx (Mm A (y ᵥ* J)) + cx (Mm A (y ᵥ* J)) * cx (Mm A y)) := by
    simp only [Nn, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; abel
  rw [this, h1, h2, hc]; simp

theorem Nac (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y z : Fin 10 → ℝ) :
    Nn A J c y * Nn A J c z = -(Nn A J c z * Nn A J c y) := by
  have h1 := h.Nsq c hc (y + z)
  rw [Nn_add, mul_add, add_mul, add_mul, h.Nsq c hc, h.Nsq c hc, zero_add, add_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1

theorem Ncu (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y : Fin 10 → ℝ) :
    Nn A J c y * Nn A J (-c) y * Nn A J c y = (4 * (y ⬝ᵥ y : ℝ) : ℂ) • Nn A J c y := by
  have h1 := congrArg cx (h.ac y)
  have h2 := congrArg cx (h.sq y)
  have h3 := congrArg cx (h.cu y)
  have h4 := congrArg cx (h.cu (y ᵥ* J))
  rw [h.iso] at h4
  simp only [cx_add, cx_mul, cx_zero, cx_smul] at h1 h2 h3 h4
  unfold Nn
  generalize cx (Mm A y) = M at *
  generalize cx (Mm A (y ᵥ* J)) = K at *
  have h1' : K * M = -(M * K) := eq_neg_of_add_eq_zero_right h1
  have e1 : (M + c • K) * (M + (-c) • K) = (2:ℂ) • (M * M) - (2 * c) • (M * K) := by
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1', h2]
    have e0 : -c * c = 1 := by linear_combination -hc
    have e0' : c * -c = 1 := by linear_combination -hc
    try rw [e0]
    try rw [e0']
    module
  have e2 : M * K * M = -(K * K * K) := by
    rw [mul_assoc, h1', mul_neg, ← mul_assoc, ← h2]
  have e3 : M * M * K = K * K * K := by rw [h2]
  have e4 : M * K * K = M * M * M := by rw [mul_assoc, h2, mul_assoc]
  rw [e1]
  simp only [mul_add, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e2, e3, e4, h3, h4]
  have e5 : c * (2 * c) = -2 := by linear_combination 2 * hc
  rw [e5]
  module

theorem NJ (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y : Fin 10 → ℝ) : Nn A J c (y ᵥ* J) = (-c) • Nn A J c y := by
  have : Mm A (-y) = -Mm A y := by have := Mm_smul A (-1) y; simpa using this
  unfold Nn
  rw [h.JJv, this, cx_neg, smul_add, smul_smul, neg_mul, hc, neg_neg, one_smul, smul_neg, neg_smul, add_comm]

theorem Npol (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y z : Fin 10 → ℝ) :
    Nn A J c z * Nn A J (-c) y * Nn A J c y + Nn A J c y * Nn A J (-c) z * Nn A J c y
      + Nn A J c y * Nn A J (-c) y * Nn A J c z =
    (8 * (y ⬝ᵥ z : ℝ) : ℂ) • Nn A J c y + (4 * (y ⬝ᵥ y : ℝ) : ℂ) • Nn A J c z := by
  have h1 := h.Ncu c hc (y + z)
  have h2 := h.Ncu c hc (y + (-1:ℝ) • z)
  have h0 := h.Ncu c hc z
  have hz : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm _ _
  simp only [Nn_add, Nn_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hz, smul_eq_mul] at h1 h2
  push_cast at h1 h2 h0 ⊢
  generalize Nn A J c y = N at *
  generalize Nn A J c z = Z at *
  generalize Nn A J (-c) y = N' at *
  generalize Nn A J (-c) z = Z' at *
  generalize ((y ⬝ᵥ y : ℝ) : ℂ) = yy at *
  generalize ((y ⬝ᵥ z : ℝ) : ℂ) = yz at *
  generalize ((z ⬝ᵥ z : ℝ) : ℂ) = zz at *
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul] at h1 h2
  linear_combination (norm := module) (1/2 : ℂ) • h1 - (1/2 : ℂ) • h2 - h0

theorem Nyzy (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y z : Fin 10 → ℝ) :
    Nn A J c y * Nn A J (-c) z * Nn A J c y =
      (4 * ((y ⬝ᵥ z : ℝ) - c * (y ⬝ᵥ (z ᵥ* J) : ℝ)) : ℂ) • Nn A J c y := by
  have h1 := h.Npol c hc y z
  have h2 := h.Npol c hc y (z ᵥ* J)
  rw [h.NJ c hc, h.NJ (-c) (by rw [neg_mul_neg, hc]), neg_neg] at h2
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h2
  have h3 := congrArg (fun X => c • X) h2
  have e1 : c * (4 * ((y ⬝ᵥ y : ℝ) : ℂ) * -c) = 4 * ((y ⬝ᵥ y : ℝ) : ℂ) := by linear_combination (-4 * ((y ⬝ᵥ y : ℝ) : ℂ)) * hc
  have e0' : c * -c = 1 := by linear_combination -hc
  simp only [smul_add, smul_smul, e0', hc, e1, one_smul] at h3
  generalize Nn A J c y = N at *
  generalize Nn A J c z = Z at *
  generalize Nn A J (-c) y = N' at *
  generalize Nn A J (-c) z = Z' at *
  linear_combination (norm := module) (1/2 : ℂ) • h1 - (1/2 : ℂ) • h3

theorem Ntri (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y z w : Fin 10 → ℝ) :
    Nn A J c y * Nn A J (-c) z * Nn A J c w + Nn A J c w * Nn A J (-c) z * Nn A J c y =
      (4 * ((y ⬝ᵥ z : ℝ) - c * (y ⬝ᵥ (z ᵥ* J) : ℝ)) : ℂ) • Nn A J c w +
      (4 * ((w ⬝ᵥ z : ℝ) - c * (w ⬝ᵥ (z ᵥ* J) : ℝ)) : ℂ) • Nn A J c y := by
  have h1 := h.Nyzy c hc (y + w) z
  have h2 := h.Nyzy c hc y z
  have h3 := h.Nyzy c hc w z
  simp only [Nn_add, add_dotProduct] at h1
  push_cast at h1
  simp only [mul_add, add_mul, smul_add] at h1
  linear_combination (norm := module) h1 - h2 - h3
theorem NT (h : Hy A J e) (c : ℂ) (y : Fin 10 → ℝ) : (Nn A J c y).transpose = Nn A J c y := by
  have : ∀ y, (Mm A y).transpose = Mm A y := fun y => by
    simp only [Mm, Matrix.transpose_sum, Matrix.transpose_smul, h.sy]
  rw [Nn, Matrix.transpose_add, Matrix.transpose_smul, cx_T, cx_T, this, this]

theorem Ntr (h : Hy A J e) (c : ℂ) (hc : c * c = -1) (y : Fin 10 → ℝ) (hy : y ⬝ᵥ y = 1) :
    (Nn A J (-c) y * Nn A J c y).trace = 24 := by
  have t1 : (cx (Mm A y) * cx (Mm A y)).trace = 12 := by
    rw [← cx_mul, cx_tr, h.tr, hy]; norm_num
  have t2 : (cx (Mm A (y ᵥ* J)) * cx (Mm A (y ᵥ* J))).trace = 12 := by
    rw [← cx_mul, h.sq, cx_mul, t1]
  have t3 : (cx (Mm A (y ᵥ* J)) * cx (Mm A y)).trace = (cx (Mm A y) * cx (Mm A (y ᵥ* J))).trace :=
    Matrix.trace_mul_comm _ _
  simp only [Nn, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, t1, t2, t3]
  linear_combination (-12) * hc

theorem Mme (h : Hy A J e) (y : Fin 10 → ℝ) : Mm A y *ᵥ e = 0 := by
  simp only [Mm, Matrix.sum_mulVec, Matrix.smul_mulVec, h.Ae, smul_zero, Finset.sum_const_zero]

theorem Np (h : Hy A J e) (c : ℂ) (y : Fin 10 → ℝ) : Nn A J c y * cx (Matrix.vecMulVec e e) = 0 := by
  have : ∀ y, Mm A y * Matrix.vecMulVec e e = 0 := fun y => by
    rw [Matrix.mul_vecMulVec, h.Mme]; ext i j; simp [Matrix.vecMulVec_apply]
  rw [Nn, add_mul, Matrix.smul_mul, ← cx_mul, ← cx_mul, this, this, cx_zero, smul_zero, add_zero]

theorem mkGr (h : Hy A J e) (g : Fin 5 → Fin 10 → ℝ) (g1 : ∀ i j, g i ⬝ᵥ g j = if i = j then 1 else 0)
    (g2 : ∀ i j, g i ⬝ᵥ (g j ᵥ* J) = 0) :
    Gr (fun i => (1/2 : ℂ) • Nn A J Complex.I (g i)) (fun i => (1/2 : ℂ) • Nn A J (-Complex.I) (g i))
      (cx (Matrix.vecMulVec e e)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI' : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, hI]
  have pT : (cx (Matrix.vecMulVec e e)).transpose = cx (Matrix.vecMulVec e e) := by
    rw [cx_T, Matrix.transpose_vecMulVec]
  have pN : ∀ c y, cx (Matrix.vecMulVec e e) * Nn A J c y = 0 := fun c y => by
    have := congrArg Matrix.transpose (h.Np c y)
    rwa [Matrix.transpose_mul, pT, h.NT, Matrix.transpose_zero] at this
  have key : ∀ c : ℂ, c * c = -1 → ∀ i j k, ((1/2 : ℂ) • Nn A J c (g i)) * ((1/2 : ℂ) • Nn A J (-c) (g j)) * ((1/2 : ℂ) • Nn A J c (g k))
      + ((1/2 : ℂ) • Nn A J c (g k)) * ((1/2 : ℂ) • Nn A J (-c) (g j)) * ((1/2 : ℂ) • Nn A J c (g i)) =
      (if i = j then (1:ℂ) else 0) • ((1/2 : ℂ) • Nn A J c (g k)) + (if j = k then (1:ℂ) else 0) • ((1/2 : ℂ) • Nn A J c (g i)) := by
    intro c hc i j k
    have h1 := h.Ntri c hc (g i) (g j) (g k)
    rw [g1, g1, g2, g2] at h1
    have e1 : (if k = j then (1:ℝ) else 0) = if j = k then (1:ℝ) else 0 := by simp only [eq_comm]
    rw [e1] at h1
    have e2 : ∀ P : Prop, ∀ [Decidable P], ((if P then (1:ℝ) else 0 : ℝ) : ℂ) = if P then (1:ℂ) else 0 := by
      intro P _; split_ifs <;> simp
    rw [e2, e2, Complex.ofReal_zero] at h1
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    linear_combination (norm := module) (1/8 : ℂ) • h1
  have anti : ∀ c : ℂ, c * c = -1 → ∀ i j, ((1/2 : ℂ) • Nn A J c (g i)) * ((1/2 : ℂ) • Nn A J c (g j)) =
      -(((1/2 : ℂ) • Nn A J c (g j)) * ((1/2 : ℂ) • Nn A J c (g i))) := by
    intro c hc i j
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h.Nac c hc (g i) (g j), smul_neg, smul_neg]
  have pp : cx (Matrix.vecMulVec e e) * cx (Matrix.vecMulVec e e) = cx (Matrix.vecMulVec e e) := by
    rw [← cx_mul, Matrix.vecMulVec_mul_vecMulVec, h.ee]; simp
  exact {
    aa := anti _ hI
    bb := anti _ hI'
    aba := key _ hI
    bab := by have := key _ hI'; rwa [neg_neg] at this
    at' := fun i => by simp only [Matrix.transpose_smul, h.NT]
    bt := fun i => by simp only [Matrix.transpose_smul, h.NT]
    tr6 := fun i => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, h.Ntr _ hI (g i) (by rw [g1, if_pos rfl]), smul_eq_mul]
      norm_num
    pp := pp
    ptr := by rw [cx_tr, Matrix.trace_vecMulVec, h.ee]; simp
    ap := fun i => by rw [Matrix.smul_mul, h.Np, smul_zero]
    bp := fun i => by rw [Matrix.smul_mul, h.Np, smul_zero]
    pa := fun i => by rw [Matrix.mul_smul, pN, smul_zero]
    pb := fun i => by rw [Matrix.mul_smul, pN, smul_zero] }

theorem complete (h : Hy A J e) (g : Fin 5 → Fin 10 → ℝ) (g1 : ∀ i j, g i ⬝ᵥ g j = if i = j then 1 else 0)
    (g2 : ∀ i j, g i ⬝ᵥ (g j ᵥ* J) = 0) (y : Fin 10 → ℝ) :
    y = ∑ i, ((y ⬝ᵥ g i) • g i + (y ⬝ᵥ (g i ᵥ* J)) • (g i ᵥ* J)) := by
  let B : Matrix (Fin 5 ⊕ Fin 5) (Fin 10) ℝ := Sum.elim g (fun i => g i ᵥ* J)
  have h1 : B * B.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply]
    rcases i with i | i <;> rcases j with j | j
    · change g i ⬝ᵥ g j = _
      rw [g1]; simp only [Sum.inl.injEq]
    · change g i ⬝ᵥ (g j ᵥ* J) = _
      rw [g2, if_neg (by simp)]
    · change (g i ᵥ* J) ⬝ᵥ g j = _
      rw [dotProduct_comm, g2, if_neg (by simp)]
    · change (g i ᵥ* J) ⬝ᵥ (g j ᵥ* J) = _
      rw [h.iso, g1]; simp only [Sum.inr.injEq]
  have h2 : B.transpose * B = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by decide)).1 h1
  have h3 : y = (y ᵥ* B.transpose) ᵥ* B := by rw [Matrix.vecMul_vecMul, h2, Matrix.vecMul_one]
  funext k
  have h4 := congrFun h3 k
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type] at h4
  rw [h4, Finset.sum_apply, ← Finset.sum_add_distrib]
  rfl

theorem N0 (h : Hy A J e) (y z : Fin 10 → ℝ) : Nn A J Complex.I y * Nn A J Complex.I z = 0 := by
  obtain ⟨g, g1, g2⟩ := basis J h.Js
  have hG := (h.mkGr g g1 g2).all0
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h0 : ∀ i j, Nn A J Complex.I (g i) * Nn A J Complex.I (g j) = 0 := by
    intro i j
    have := hG i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hz : ∀ s : Finset (Fin 5), ∀ f : Fin 5 → Fin 10 → ℝ, Nn A J Complex.I (∑ i ∈ s, f i) = ∑ i ∈ s, Nn A J Complex.I (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => have := Nn_smul A J Complex.I 0 0; simpa using this
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nn_add, ih]
  have ex : ∀ y, ∃ d : Fin 5 → ℂ, Nn A J Complex.I y = ∑ i, d i • Nn A J Complex.I (g i) := by
    intro y
    refine ⟨fun i => ((y ⬝ᵥ g i : ℝ) : ℂ) + ((y ⬝ᵥ (g i ᵥ* J) : ℝ) : ℂ) * (-Complex.I), ?_⟩
    conv_lhs => rw [h.complete g g1 g2 y]
    rw [hz]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nn_add, Nn_smul, Nn_smul, h.NJ _ hI, smul_smul, add_smul]
  obtain ⟨d, hd⟩ := ex y
  obtain ⟨d', hd'⟩ := ex z
  rw [hd, hd', Finset.sum_mul]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, h0, smul_zero, smul_zero]

theorem cupol (h : Hy A J e) (y z : Fin 10 → ℝ) : Mm A y * Mm A y * Mm A z + Mm A y * Mm A z * Mm A y + Mm A z * Mm A y * Mm A y =
    (2 * (y ⬝ᵥ z)) • Mm A y + (y ⬝ᵥ y) • Mm A z := by
  have h1 := h.cu (y + z)
  have h2 := h.cu (y + (-1:ℝ) • z)
  have h0 := h.cu z
  have hz : z ⬝ᵥ y = y ⬝ᵥ z := dotProduct_comm _ _
  simp only [Mm_add, Mm_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hz, smul_eq_mul] at h1 h2
  generalize Mm A y = N at *
  generalize Mm A z = Z at *
  generalize y ⬝ᵥ y = yy at *
  generalize y ⬝ᵥ z = yz at *
  generalize z ⬝ᵥ z = zz at *
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul] at h1 h2
  linear_combination (norm := module) (1/2 : ℝ) • h1 - (1/2 : ℝ) • h2 - h0

theorem fin (h : Hy A J e) (y z : Fin 10 → ℝ) :
    Mm A y * Mm A z * Mm A y = (y ⬝ᵥ z) • Mm A y - ((y ᵥ* J) ⬝ᵥ z) • Mm A (y ᵥ* J) := by
  have sp : ∀ y z, Mm A y * Mm A z = Mm A (y ᵥ* J) * Mm A (z ᵥ* J) ∧ Mm A y * Mm A (z ᵥ* J) = -(Mm A (y ᵥ* J) * Mm A z) := by
    intro y z
    have h1 := h.N0 y z
    have h2 : cx (Mm A y * Mm A z - Mm A (y ᵥ* J) * Mm A (z ᵥ* J)) +
        Complex.I • cx (Mm A y * Mm A (z ᵥ* J) + Mm A (y ᵥ* J) * Mm A z) = 0 := by
      rw [← h1]
      simp only [Nn, mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, cx_sub, cx_add, cx_mul, smul_add]
      module
    obtain ⟨a1, a2⟩ := cx_split _ _ h2
    exact ⟨sub_eq_zero.1 a1, eq_neg_of_add_eq_zero_left a2⟩
  have c1 := h.cupol y z
  have c2 := h.cupol (y ᵥ* J) z
  rw [h.sq, mul_assoc (Mm A z) (Mm A (y ᵥ* J)), h.sq, h.iso] at c2
  have c3 : Mm A (y ᵥ* J) * Mm A z * Mm A (y ᵥ* J) = -(Mm A y * Mm A z * Mm A y) := by
    have a1 : Mm A (y ᵥ* J) * Mm A z = -(Mm A y * Mm A (z ᵥ* J)) := by rw [(sp y z).2, neg_neg]
    rw [a1, neg_mul, mul_assoc, ← (sp z y).1, ← mul_assoc]
  rw [c3] at c2
  rw [mul_assoc (Mm A z)] at c1
  linear_combination (norm := module) (1/2 : ℝ) • c1 - (1/2 : ℝ) • c2
end Hy

/-- the algebra leaf -/
theorem main (A : Fin 10 → Matrix (Fin 21) (Fin 21) ℝ) (J : Matrix (Fin 10) (Fin 10) ℝ) (e : Fin 21 → ℝ) (h : Hy A J e)
    (y z : Fin 10 → ℝ) : (∑ s, y s • A s) * (∑ s, z s • A s) * (∑ s, y s • A s) =
      (∑ s, y s * z s) • (∑ s, y s • A s) - (∑ s, (y ᵥ* J) s * z s) • (∑ s, (y ᵥ* J) s • A s) := h.fin y z

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro A J e M h1 h2 h3 h4 h5 h6 h7 h8 h9 y z
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2.main A J e ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ y z
