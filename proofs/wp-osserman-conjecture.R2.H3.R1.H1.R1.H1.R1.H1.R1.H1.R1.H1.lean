import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open scoped BigOperators

section BasicHelpers

private lemma poly2_zero {a0 a1 a2 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma poly3_zero {a0 a1 a2 a3 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma poly4_zero {a0 a1 a2 a3 a4 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2; have hm2 := h (-2)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma poly6_zero {a0 a1 a2 a3 a4 a5 a6 : ℝ}
    (h : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 + a5 * t ^ 5 + a6 * t ^ 6 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2; have hm2 := h (-2)
  have h3 := h 3; have hm3 := h (-3)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma symm_ac {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (h1 : ∀ a b c d, T a b c d = T b a c d) (h2 : ∀ a b c d, T a b c d = T a c b d)
    (a b c d : Fin 32) : T a b c d = T c b a d := by
  rw [h1 a b c d, h2 b a c d, h1 b c a d]

private lemma symm_ad {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (h1 : ∀ a b c d, T a b c d = T b a c d) (h2 : ∀ a b c d, T a b c d = T a c b d)
    (h3 : ∀ a b c d, T a b c d = T a b d c) (a b c d : Fin 32) : T a b c d = T d b c a := by
  rw [symm_ac h1 h2 a b c d, h3 c b a d, symm_ac h1 h2 c b d a]

private lemma symm_bd {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (h2 : ∀ a b c d, T a b c d = T a c b d) (h3 : ∀ a b c d, T a b c d = T a b d c)
    (a b c d : Fin 32) : T a b c d = T a d c b := by
  rw [h2 a b c d, h3 a c b d, h2 a c d b]

private lemma symm3_add_smul {n : ℕ} {S : Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ a b c, S a b c = S b a c) (h2 : ∀ a b c, S a b c = S a c b)
    (v u : Fin n → ℝ) (r : ℝ) :
    (∑ a, ∑ b, ∑ c, S a b c * (v + r • u) a * (v + r • u) b * (v + r • u) c) =
      (∑ a, ∑ b, ∑ c, S a b c * v a * v b * v c) +
      3 * r * (∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c) +
      3 * r ^ 2 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c) +
      r ^ 3 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * u c) := by
  have l2 : ∑ a, ∑ b, ∑ c, S a b c * v a * u b * v c = ∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_; rw [h1 b a c]; ring
  have l3 : ∑ a, ∑ b, ∑ c, S a b c * v a * v b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c := by
    rw [← l2]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; rw [h2 a c b]; ring
  have q2 : ∑ a, ∑ b, ∑ c, S a b c * u a * v b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c := by
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_; rw [h2 a c b]; ring
  have q3 : ∑ a, ∑ b, ∑ c, S a b c * v a * u b * u c = ∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c := by
    rw [← q2, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_; rw [h1 b a c]; ring
  have hex : (∑ a, ∑ b, ∑ c, S a b c * (v + r • u) a * (v + r • u) b * (v + r • u) c) =
      (∑ a, ∑ b, ∑ c, S a b c * v a * v b * v c) +
      r * ((∑ a, ∑ b, ∑ c, S a b c * u a * v b * v c) +
           (∑ a, ∑ b, ∑ c, S a b c * v a * u b * v c) +
           (∑ a, ∑ b, ∑ c, S a b c * v a * v b * u c)) +
      r ^ 2 * ((∑ a, ∑ b, ∑ c, S a b c * u a * u b * v c) +
               (∑ a, ∑ b, ∑ c, S a b c * u a * v b * u c) +
               (∑ a, ∑ b, ∑ c, S a b c * v a * u b * u c)) +
      r ^ 3 * (∑ a, ∑ b, ∑ c, S a b c * u a * u b * u c) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  rw [hex, l2, l3, q2, q3]; ring

private def quartic {n : ℕ} (S : Fin n → Fin n → Fin n → Fin n → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * z a * z b * z c * z d

private def qgrad {n : ℕ} (S : Fin n → Fin n → Fin n → Fin n → ℝ) (z : Fin n → ℝ) (a : Fin n) : ℝ :=
  ∑ b, ∑ c, ∑ d, S a b c d * z b * z c * z d

private lemma symm4_add_smul {n : ℕ} {S : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h1 : ∀ a b c d, S a b c d = S b a c d)
    (h2 : ∀ a b c d, S a b c d = S a c b d)
    (h3 : ∀ a b c d, S a b c d = S a b d c)
    (v u : Fin n → ℝ) (r : ℝ) :
    quartic S (v + r • u) =
      quartic S v +
      4 * r * (∑ a, qgrad S v a * u a) +
      6 * r ^ 2 * (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d) +
      4 * r ^ 3 * (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * u c * v d) +
      r ^ 4 * quartic S u := by
  have l1 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * v c * v d = ∑ a, qgrad S v a * u a := by
    simp only [qgrad, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have l2 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * v c * v d = ∑ a, qgrad S v a * u a := by
    rw [← l1, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h1 b a c d]; ring
  have l3 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * v b * u c * v d = ∑ a, qgrad S v a * u a := by
    rw [← l2]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h2 a c b d]; ring
  have l4 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * v b * v c * u d = ∑ a, qgrad S v a * u a := by
    rw [← l3]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h3 a b d c]; ring
  have q1 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * u c * v d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d := by
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h2 a c b d]; ring
  have q2 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * v c * u d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d := by
    rw [← q1]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h3 a b d c]; ring
  have q3 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * u c * v d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d := by
    rw [← q1, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h1 b a c d]; ring
  have q4 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * v c * u d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d := by
    rw [← q3]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h3 a b d c]; ring
  have q5 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * v b * u c * u d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d := by
    rw [← q4]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h2 a c b d]; ring
  have c1 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * u d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * u c * v d := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h3 a b d c]; ring
  have c2 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * u c * u d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * u c * v d := by
    rw [← c1]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h2 a c b d]; ring
  have c3 : ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * u c * u d =
      ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * u c * v d := by
    rw [← c2, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_; rw [h1 b a c d]; ring
  have hex : quartic S (v + r • u) = quartic S v +
      r * ((∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * v c * v d) +
           (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * v c * v d) +
           (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * v b * u c * v d) +
           (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * v b * v c * u d)) +
      r ^ 2 * ((∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * u c * v d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * v c * u d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * u c * v d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * v c * u d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * v b * u c * u d)) +
      r ^ 3 * ((∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * u c * v d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * u d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * v b * u c * u d) +
               (∑ a, ∑ b, ∑ c, ∑ d, S a b c d * v a * u b * u c * u d)) +
      r ^ 4 * quartic S u := by
    simp only [quartic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hex, l1, l2, l3, l4, q1, q2, q3, q4, q5, c1, c2, c3]; ring

private lemma symm_mat_eq_of_quad {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.transpose = M) (hN : N.transpose = N)
    (h : ∀ x : Fin n → ℝ, ∑ i, ∑ j, M i j * x i * x j = ∑ i, ∑ j, N i j * x i * x j) :
    M = N := by
  have hdiff : ∀ x : Fin n → ℝ, ∑ i, ∑ j, (M - N) i j * x i * x j = 0 := by
    intro x; have hx := h x
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]; linarith
  have hsym : ∀ i j, (M - N) j i = (M - N) i j := by
    intro i j
    have e1 := congrFun (congrFun hM i) j; have e2 := congrFun (congrFun hN i) j
    simp only [Matrix.transpose_apply] at e1 e2; simp only [Matrix.sub_apply, e1, e2]
  ext i j
  have hp := hdiff (Pi.single i 1 + Pi.single j 1)
  have hm := hdiff (Pi.single i 1 - Pi.single j 1)
  have hquad : ∀ u v : Fin n → ℝ,
      (∑ a, ∑ b, (M - N) a b * (u a + v a) * (u b + v b)) -
      (∑ a, ∑ b, (M - N) a b * (u a - v a) * (u b - v b)) =
      4 * ∑ a, ∑ b, (M - N) a b * u a * v b := by
    intro u v
    have hsw : ∑ a, ∑ b, (M - N) a b * v a * u b = ∑ a, ∑ b, (M - N) a b * u a * v b := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym a b]; ring
    have hexp : (∑ a, ∑ b, (M - N) a b * (u a + v a) * (u b + v b)) -
        (∑ a, ∑ b, (M - N) a b * (u a - v a) * (u b - v b)) =
        2 * (∑ a, ∑ b, (M - N) a b * u a * v b) + 2 * (∑ a, ∑ b, (M - N) a b * v a * u b) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hbil := hquad (Pi.single i 1) (Pi.single j 1)
  simp only [Pi.add_apply, Pi.sub_apply] at hp hm
  have hsing : ∑ a, ∑ b, (M - N) a b * (Pi.single i (1 : ℝ) : Fin n → ℝ) a *
      (Pi.single j (1 : ℝ) : Fin n → ℝ) b = (M - N) i j := by
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  rw [hp, hm, hsing] at hbil
  have : (M - N) i j = 0 := by linarith
  simp only [Matrix.sub_apply] at this; linarith

private lemma sum_fin32_cons (f : Fin 32 → ℝ) :
    ∑ a : Fin 32, f a = f 0 + ∑ i : Fin 31, f i.succ := Fin.sum_univ_succ f

private def idxX (i : Fin 24) : Fin 31 := ⟨i.val, by omega⟩
private def idxY (s : Fin 7) : Fin 31 := ⟨24 + s.val, by omega⟩

private lemma idxX_succ (i : Fin 24) : (idxX i).succ = ⟨1 + i.val, by omega⟩ := by
  ext; simp [idxX]; omega

private lemma idxY_succ (s : Fin 7) : (idxY s).succ = ⟨25 + s.val, by omega⟩ := by
  ext; simp [idxY]; omega

private def pack2 (t : ℝ) (v : Fin 31 → ℝ) : Fin 32 → ℝ := Fin.cons t v

private def packXY (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) : Fin 31 → ℝ :=
  fun a => if h : a.val < 24 then x ⟨a.val, h⟩ else y ⟨a.val - 24, by omega⟩

private lemma packXY_idxX (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) (i : Fin 24) :
    packXY x y (idxX i) = x i := by
  simp [packXY, idxX, i.isLt]

private lemma packXY_idxY (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) (s : Fin 7) :
    packXY x y (idxY s) = y s := by
  have h : ¬ ((idxY s).val < 24) := by dsimp [idxY]; omega
  rw [packXY, dif_neg h]
  congr 1; ext; dsimp [idxY]; omega

private lemma sum_fin31_split (f : Fin 31 → ℝ) :
    ∑ a : Fin 31, f a = (∑ i : Fin 24, f (idxX i)) + ∑ s : Fin 7, f (idxY s) := by
  let e : Fin 24 ⊕ Fin 7 ≃ Fin 31 :=
    { toFun := Sum.elim idxX idxY
      invFun := fun a => if h : a.val < 24 then Sum.inl ⟨a.val, h⟩ else Sum.inr ⟨a.val - 24, by omega⟩
      left_inv := fun z => by
        cases z with
        | inl i => simp [idxX, i.isLt]
        | inr s =>
          have h : ¬ ((idxY s).val < 24) := by dsimp [idxY]; omega
          dsimp only [Sum.elim_inr]
          rw [dif_neg h]
          congr 1; ext; dsimp [idxY]; omega
      right_inv := fun a => by
        by_cases h : a.val < 24
        · simp [h, idxX]
        · dsimp only; rw [dif_neg h]; dsimp only [Sum.elim_inr, idxY]; ext; dsimp; omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]; rfl

private lemma exists_orth7_sending_e0 {y : Fin 7 → ℝ} (hy : ∑ s, y s * y s = 1) :
    ∃ R : Matrix (Fin 7) (Fin 7) ℝ, R.transpose * R = 1 ∧ ∀ s, R s 0 = y s := by
  by_cases hye : y = Pi.single 0 1
  · refine ⟨1, by simp, fun s => ?_⟩
    rw [hye]; by_cases hs : s = 0 <;> simp [hs, Matrix.one_apply]
  · set e0 : Fin 7 → ℝ := Pi.single 0 1
    set w : Fin 7 → ℝ := y - e0
    have hnw_pos : 0 < ∑ s, w s * w s := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) fun h0 =>
        sub_ne_zero.2 hye (funext fun s => mul_self_eq_zero.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h0.symm s (Finset.mem_univ s)))
    set nw := ∑ s, w s * w s
    set R : Matrix (Fin 7) (Fin 7) ℝ := 1 - (2 / nw) • Matrix.vecMulVec w w
    have hRT : R.transpose = R := by
      simp [R, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
    have hRR : R * R = 1 := by
      have hvw : Matrix.vecMulVec w w * Matrix.vecMulVec w w = nw • Matrix.vecMulVec w w := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          nw, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      calc R * R
          = (1 - (2 / nw) • Matrix.vecMulVec w w) * (1 - (2 / nw) • Matrix.vecMulVec w w) := rfl
        _ = 1 - (2 / nw) • Matrix.vecMulVec w w - (2 / nw) • Matrix.vecMulVec w w +
            ((2 / nw) * (2 / nw)) • (Matrix.vecMulVec w w * Matrix.vecMulVec w w) := by
              ext i j
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
                Matrix.smul_apply, smul_eq_mul]
              ring
        _ = 1 := by
              rw [hvw, smul_smul]
              ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                Matrix.one_apply, smul_eq_mul]
              field_simp [hnw_pos.ne']; ring
    have hnw_eq : nw = 2 - 2 * y 0 := by
      have hex : ∑ s, (y s - e0 s) * (y s - e0 s) =
          (∑ s, y s * y s) - 2 * (∑ s, y s * e0 s) + ∑ s, e0 s * e0 s := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      have hye0 : ∑ s, y s * e0 s = y 0 := by
        rw [Finset.sum_eq_single 0 (fun s _ hs => by simp [e0, Pi.single_eq_of_ne hs]) (by simp)]; simp [e0]
      have he02 : ∑ s, e0 s * e0 s = 1 := by simp [e0, Pi.single_apply]
      change ∑ s, (y s - e0 s) * (y s - e0 s) = 2 - 2 * y 0
      rw [hex, hy, hye0, he02]; ring
    refine ⟨R, by rw [hRT, hRR], fun s => ?_⟩
    simp only [R, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, w, Pi.sub_apply, e0]
    have h1 : (if s = 0 then (1 : ℝ) else 0) = (Pi.single 0 (1 : ℝ) : Fin 7 → ℝ) s := by
      by_cases hs : s = 0 <;> simp [hs]
    rw [h1]; simp only [Pi.single_eq_same]
    field_simp [hnw_pos.ne']; rw [hnw_eq]; ring

private lemma finrank_range_idemp {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P * P = P) {k : ℕ} (htr : P.trace = (k : ℝ)) :
    Module.finrank ℝ (LinearMap.range P.toLin') = k := by
  have hid : IsIdempotentElem P.toLin' := by
    show P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  have h1 : (Module.finrank ℝ (LinearMap.range P.toLin') : ℝ) = (k : ℝ) := by
    rw [← (LinearMap.IsIdempotentElem.isProj_range _ hid).trace, Matrix.trace_toLin'_eq, htr]
  exact_mod_cast h1

private lemma exists_nonzero_ker_of_finrank_lt {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (f : V →ₗ[ℝ] W) (h : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ x : V, x ≠ 0 ∧ f x = 0 := by
  have hne : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hxne, LinearMap.mem_ker.1 hxmem⟩

private lemma vec_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < ∑ i, x i * x i :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 =>
    hx (funext fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 h0.symm i (Finset.mem_univ i)))

end BasicHelpers

section OTExtraction

private def Bdiag (i : Fin 31) : ℝ := if i.val < 24 then 2 else -6

private def f2_of (v : Fin 31 → ℝ) : ℝ := ∑ i : Fin 31, Bdiag i * v i * v i

private def f3_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (v : Fin 31 → ℝ) : ℝ :=
  4 * ∑ i : Fin 31, ∑ j : Fin 31, ∑ k : Fin 31, T 0 i.succ j.succ k.succ * v i * v j * v k

private def f4_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (v : Fin 31 → ℝ) : ℝ :=
  ∑ i : Fin 31, ∑ j : Fin 31, ∑ k : Fin 31, ∑ l : Fin 31, T i.succ j.succ k.succ l.succ * v i * v j * v k * v l

private def gf3_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (v : Fin 31 → ℝ) (i : Fin 31) : ℝ :=
  12 * ∑ j : Fin 31, ∑ k : Fin 31, T 0 i.succ j.succ k.succ * v j * v k

private def gf4_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (v : Fin 31 → ℝ) (i : Fin 31) : ℝ :=
  4 * ∑ j : Fin 31, ∑ k : Fin 31, ∑ l : Fin 31, T i.succ j.succ k.succ l.succ * v j * v k * v l

private def f4_40_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (x : Fin 24 → ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24,
    T (idxX i).succ (idxX j).succ (idxX k).succ (idxX l).succ * x i * x j * x k * x l

private def f4_31_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) : ℝ :=
  4 * ∑ s : Fin 7, y s * ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
    T (idxY s).succ (idxX i).succ (idxX j).succ (idxX k).succ * x i * x j * x k

private def f4_22_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) : ℝ :=
  6 * ∑ i : Fin 24, ∑ j : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7,
    T (idxX i).succ (idxX j).succ (idxY s).succ (idxY u).succ * x i * x j * y s * y u

private def f4_13_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) : ℝ :=
  4 * ∑ i : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7,
    T (idxX i).succ (idxY s).succ (idxY u).succ (idxY w).succ * x i * y s * y u * y w

private def f4_04_of (T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ) (y : Fin 7 → ℝ) : ℝ :=
  ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7, ∑ z : Fin 7,
    T (idxY s).succ (idxY u).succ (idxY w).succ (idxY z).succ * y s * y u * y w * y z

private def pform (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ) (s : Fin 7) (x : Fin 24 → ℝ) : ℝ :=
  ∑ i, ∑ j, A s i j * x i * x j

private def qform (Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ) (a : Fin 7) (x : Fin 24 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, Q a i j k * x i * x j * x k

private def gqform (Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ) (a : Fin 7) (x : Fin 24 → ℝ) (i : Fin 24) : ℝ :=
  3 * ∑ j, ∑ k, Q a i j k * x j * x k

private def Ay_of (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ) (y : Fin 7 → ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  ∑ s, y s • A s

private lemma T_000i_zero {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hG : ∀ z : Fin 32 → ℝ, ∑ a, (∑ b, ∑ c, ∑ d, T a b c d * z b * z c * z d) ^ 2 = (∑ a, z a * z a) ^ 3)
    (h0000 : T 0 0 0 0 = 1) (i : Fin 31) : T 0 0 0 i.succ = 0 := by
  have hg := hG (Pi.single 0 1)
  have he0 : ∑ a : Fin 32, (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) a *
      (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) a = 1 := by simp [Pi.single_apply]
  have hsing : ∀ a : Fin 32, ∑ b, ∑ c, ∑ d, T a b c d * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) b *
      (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) c * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) d = T a 0 0 0 := by
    intro a
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]
    rw [Finset.sum_eq_single 0 (fun d _ hd => by simp [Pi.single_eq_of_ne hd]) (by simp)]
    simp
  simp_rw [hsing] at hg; rw [he0, one_pow, sum_fin32_cons, h0000] at hg
  have hsum : ∑ j : Fin 31, T j.succ 0 0 0 ^ 2 = 0 := by linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hsum i (Finset.mem_univ i)
  have hi0 : T i.succ 0 0 0 = 0 := sq_eq_zero_iff.1 hi
  rw [symm_ad t1 t2 t3 0 0 0 i.succ]; exact hi0

private lemma qgrad_pack2_exp {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (h0000 : T 0 0 0 0 = 1) (h000i : ∀ i : Fin 31, T 0 0 0 i.succ = 0)
    (t : ℝ) (v : Fin 31 → ℝ) :
    qgrad T (pack2 t v) 0 =
      t ^ 3 + 3 * t * (∑ i : Fin 31, ∑ j : Fin 31, T 0 0 i.succ j.succ * v i * v j) +
        (∑ i : Fin 31, ∑ j : Fin 31, ∑ k : Fin 31, T 0 i.succ j.succ k.succ * v i * v j * v k) ∧
    ∀ i : Fin 31, qgrad T (pack2 t v) i.succ =
      3 * t ^ 2 * (∑ j : Fin 31, T 0 0 i.succ j.succ * v j) +
      3 * t * (∑ j : Fin 31, ∑ k : Fin 31, T 0 i.succ j.succ k.succ * v j * v k) +
      (∑ j : Fin 31, ∑ k : Fin 31, ∑ l : Fin 31, T i.succ j.succ k.succ l.succ * v j * v k * v l) := by
  have hp : pack2 t v = pack2 0 v + t • Pi.single 0 1 := by
    funext a; refine Fin.cases (by simp [pack2]) (fun i => by simp [pack2, Fin.succ_ne_zero]) a
  have hq : ∀ a : Fin 32, qgrad T (pack2 t v) a =
      (∑ j : Fin 31, ∑ k : Fin 31, ∑ l : Fin 31, T a j.succ k.succ l.succ * v j * v k * v l) +
      3 * t * (∑ j : Fin 31, ∑ k : Fin 31, T a 0 j.succ k.succ * v j * v k) +
      3 * t ^ 2 * (∑ j : Fin 31, T a 0 0 j.succ * v j) +
      t ^ 3 * T a 0 0 0 := by
    intro a; rw [qgrad, hp]
    rw [symm3_add_smul (S := fun b c d => T a b c d) (fun _ _ _ => t2 _ _ _ _) (fun _ _ _ => t3 _ _ _ _)]
    have s0 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        T a b c d * pack2 0 v b * pack2 0 v c * pack2 0 v d =
        ∑ j : Fin 31, ∑ k : Fin 31, ∑ l : Fin 31, T a j.succ k.succ l.succ * v j * v k * v l := by
      simp [sum_fin32_cons, pack2]
    have s1 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        T a b c d * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) b * pack2 0 v c * pack2 0 v d =
        ∑ j : Fin 31, ∑ k : Fin 31, T a 0 j.succ k.succ * v j * v k := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      simp [sum_fin32_cons, pack2]
    have s2 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        T a b c d * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) b * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) c * pack2 0 v d =
        ∑ j : Fin 31, T a 0 0 j.succ * v j := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]
      simp [sum_fin32_cons, pack2]
    have s3 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        T a b c d * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) b * (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) c *
          (Pi.single 0 (1 : ℝ) : Fin 32 → ℝ) d = T a 0 0 0 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]
      rw [Finset.sum_eq_single 0 (fun d _ hd => by simp [Pi.single_eq_of_ne hd]) (by simp)]
      simp
    rw [s0, s1, s2, s3]
  refine ⟨?_, fun i => ?_⟩
  · rw [hq 0, h0000]
    have hz : ∑ j : Fin 31, T 0 0 0 j.succ * v j = 0 := Finset.sum_eq_zero fun j _ => by rw [h000i j, zero_mul]
    rw [hz]; ring
  · rw [hq i.succ]
    have hi0 : T i.succ 0 0 0 = 0 := by rw [← symm_ad t1 t2 t3 0 0 0 i.succ]; exact h000i i
    have h1' : ∑ j : Fin 31, T i.succ 0 0 j.succ * v j = ∑ j : Fin 31, T 0 0 i.succ j.succ * v j :=
      Finset.sum_congr rfl fun j _ => by rw [symm_ac t1 t2 0 0 i.succ j.succ]
    have h2' : ∑ j : Fin 31, ∑ k : Fin 31, T i.succ 0 j.succ k.succ * v j * v k =
        ∑ j : Fin 31, ∑ k : Fin 31, T 0 i.succ j.succ k.succ * v j * v k :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [t1]
    rw [hi0, h1', h2']; ring

private lemma ot_t_pdes {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hG : ∀ z : Fin 32 → ℝ, ∑ a, (∑ b, ∑ c, ∑ d, T a b c d * z b * z c * z d) ^ 2 = (∑ a, z a * z a) ^ 3)
    (h0000 : T 0 0 0 0 = 1) (h000i : ∀ i : Fin 31, T 0 0 0 i.succ = 0)
    (h00ij : ∀ i j : Fin 31, 6 * T 0 0 i.succ j.succ = if i = j then Bdiag i else 0) :
    (∀ v, 2 * f3_of T v + ∑ i : Fin 31, Bdiag i * v i * gf3_of T v i = 0) ∧
    (∀ v, 4 * f2_of v ^ 2 + (∑ i : Fin 31, gf3_of T v i ^ 2) +
        4 * ∑ i : Fin 31, Bdiag i * v i * gf4_of T v i = 48 * (∑ i, v i * v i) ^ 2) ∧
    (∀ v, 2 * f2_of v * f3_of T v + ∑ i : Fin 31, gf3_of T v i * gf4_of T v i = 0) ∧
    (∀ v, f3_of T v ^ 2 + ∑ i : Fin 31, gf4_of T v i ^ 2 = 16 * (∑ i, v i * v i) ^ 3) := by
  have h00_v : ∀ (v : Fin 31 → ℝ) (i : Fin 31),
      ∑ j : Fin 31, T 0 0 i.succ j.succ * v j = (1 / 6 : ℝ) * Bdiag i * v i := by
    intro v i
    have : ∑ j : Fin 31, T 0 0 i.succ j.succ * v j =
        ∑ j : Fin 31, ((1 / 6 : ℝ) * (if i = j then Bdiag i else 0)) * v j :=
      Finset.sum_congr rfl fun j _ => by congr 1; linarith [h00ij i j]
    rw [this, Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [ite_true]
  have hG0 : ∀ t v, qgrad T (pack2 t v) 0 =
      t ^ 3 + (1 / 2 : ℝ) * t * f2_of v + (1 / 4 : ℝ) * f3_of T v := by
    intro t v
    rw [(qgrad_pack2_exp t1 t2 t3 h0000 h000i t v).1]
    have h2 : ∑ i : Fin 31, ∑ j : Fin 31, T 0 0 i.succ j.succ * v i * v j = (1 / 6 : ℝ) * f2_of v := by
      simp only [f2_of, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : Fin 31, T 0 0 i.succ j.succ * v i * v j = v i * ∑ j, T 0 0 i.succ j.succ * v j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, h00_v v i]; ring
    rw [h2]; simp only [f3_of]; ring
  have hGi : ∀ t v i, qgrad T (pack2 t v) i.succ =
      (1 / 2 : ℝ) * t ^ 2 * Bdiag i * v i + (1 / 4 : ℝ) * t * gf3_of T v i + (1 / 4 : ℝ) * gf4_of T v i := by
    intro t v i
    rw [(qgrad_pack2_exp t1 t2 t3 h0000 h000i t v).2 i, h00_v v i]
    simp only [gf3_of, gf4_of]; ring
  have hPDE : ∀ v, (2 * f3_of T v + ∑ i : Fin 31, Bdiag i * v i * gf3_of T v i = 0) ∧
      (4 * f2_of v ^ 2 + (∑ i : Fin 31, gf3_of T v i ^ 2) +
        4 * ∑ i : Fin 31, Bdiag i * v i * gf4_of T v i = 48 * (∑ i, v i * v i) ^ 2) ∧
      (2 * f2_of v * f3_of T v + ∑ i : Fin 31, gf3_of T v i * gf4_of T v i = 0) ∧
      (f3_of T v ^ 2 + ∑ i : Fin 31, gf4_of T v i ^ 2 = 16 * (∑ i, v i * v i) ^ 3) := by
    intro v
    set nv := ∑ i, v i * v i
    have hpoly : ∀ t : ℝ,
        ((1 / 16 : ℝ) * f3_of T v ^ 2 + (1 / 16 : ℝ) * (∑ i, gf4_of T v i ^ 2) - nv ^ 3) +
        ((1 / 4 : ℝ) * f2_of v * f3_of T v + (1 / 8 : ℝ) * ∑ i, gf3_of T v i * gf4_of T v i) * t +
        ((1 / 4 : ℝ) * f2_of v ^ 2 + (1 / 16 : ℝ) * (∑ i, gf3_of T v i ^ 2) +
          (1 / 4 : ℝ) * (∑ i, Bdiag i * v i * gf4_of T v i) - 3 * nv ^ 2) * t ^ 2 +
        ((1 / 2 : ℝ) * f3_of T v + (1 / 4 : ℝ) * ∑ i, Bdiag i * v i * gf3_of T v i) * t ^ 3 +
        (f2_of v + (1 / 4 : ℝ) * (∑ i, (Bdiag i * v i) ^ 2) - 3 * nv) * t ^ 4 +
        0 * t ^ 5 + 0 * t ^ 6 = 0 := by
      intro t
      have hg := hG (pack2 t v)
      have hnorm : ∑ a : Fin 32, pack2 t v a * pack2 t v a = t ^ 2 + nv := by
        rw [sum_fin32_cons]; simp only [pack2, Fin.cons_zero, Fin.cons_succ, nv]; ring
      rw [hnorm, sum_fin32_cons] at hg
      change qgrad T (pack2 t v) 0 ^ 2 + ∑ i : Fin 31, qgrad T (pack2 t v) i.succ ^ 2 = (t ^ 2 + nv) ^ 3 at hg
      rw [hG0 t v] at hg; simp_rw [hGi t v] at hg
      have hexp : ∑ i : Fin 31, ((1 / 2 : ℝ) * t ^ 2 * Bdiag i * v i +
          (1 / 4 : ℝ) * t * gf3_of T v i + (1 / 4 : ℝ) * gf4_of T v i) ^ 2 =
          (1 / 16 : ℝ) * (∑ i, gf4_of T v i ^ 2) +
          ((1 / 8 : ℝ) * ∑ i, gf3_of T v i * gf4_of T v i) * t +
          ((1 / 16 : ℝ) * (∑ i, gf3_of T v i ^ 2) + (1 / 4 : ℝ) * ∑ i, Bdiag i * v i * gf4_of T v i) * t ^ 2 +
          ((1 / 4 : ℝ) * ∑ i, Bdiag i * v i * gf3_of T v i) * t ^ 3 +
          ((1 / 4 : ℝ) * ∑ i, (Bdiag i * v i) ^ 2) * t ^ 4 := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp] at hg; linarith
    obtain ⟨hc0, hc1, hc2, hc3, _, _, _⟩ := poly6_zero hpoly
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨fun v => (hPDE v).1, fun v => (hPDE v).2.1, fun v => (hPDE v).2.2.1, fun v => (hPDE v).2.2.2⟩

private lemma ot_f2_xy (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) :
    f2_of (packXY x y) = 2 * (∑ i, x i * x i) - 6 * (∑ s, y s * y s) := by
  simp only [f2_of, sum_fin31_split, packXY_idxX, packXY_idxY]
  have hx : ∑ i : Fin 24, Bdiag (idxX i) * x i * x i = 2 * ∑ i, x i * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Bdiag, idxX, i.isLt]; ring
  have hy : ∑ s : Fin 7, Bdiag (idxY s) * y s * y s = -6 * ∑ s, y s * y s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
      have : ¬ (24 + s.val < 24) := by omega
      simp [Bdiag, idxY, this]; ring
  rw [hx, hy]; ring

private lemma ot_f3_eq {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    {A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ}
    (t2 : ∀ a b c d, T a b c d = T a c b d) (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hA : ∀ s i j, A s i j = 3 / 2 * T 0 (idxY s).succ (idxX i).succ (idxX j).succ)
    (hPDE3 : ∀ v, 2 * f3_of T v + ∑ i : Fin 31, Bdiag i * v i * gf3_of T v i = 0) :
    (∀ x y, f3_of T (packXY x y) = 8 * ∑ s : Fin 7, y s * pform A s x) ∧
    (∀ x y i, gf3_of T (packXY x y) (idxX i) = 16 * ∑ s : Fin 7, y s * ∑ j, A s i j * x j) ∧
    (∀ x y s, gf3_of T (packXY x y) (idxY s) = 8 * pform A s x) ∧
    (∀ y : Fin 7 → ℝ, ∑ s : Fin 7, ∑ r : Fin 7, ∑ u : Fin 7,
      T 0 (idxY s).succ (idxY r).succ (idxY u).succ * y s * y r * y u = 0) := by
  have hAT : ∀ s i j, A s j i = A s i j := fun s i j => by rw [hA, hA, t3]
  let f3_30 : (Fin 24 → ℝ) → ℝ := fun x => 4 * ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
    T 0 (idxX i).succ (idxX j).succ (idxX k).succ * x i * x j * x k
  let f3_21 : (Fin 24 → ℝ) → (Fin 7 → ℝ) → ℝ := fun x y =>
    8 * ∑ s : Fin 7, y s * pform A s x
  let f3_12 : (Fin 24 → ℝ) → (Fin 7 → ℝ) → ℝ := fun x y =>
    12 * ∑ i : Fin 24, ∑ s : Fin 7, ∑ r : Fin 7,
      T 0 (idxX i).succ (idxY s).succ (idxY r).succ * x i * y s * y r
  let f3_03 : (Fin 7 → ℝ) → ℝ := fun y =>
    4 * ∑ s : Fin 7, ∑ r : Fin 7, ∑ u : Fin 7,
      T 0 (idxY s).succ (idxY r).succ (idxY u).succ * y s * y r * y u
  have hsplit : ∀ x y, f3_of T (packXY x y) = f3_30 x + f3_21 x y + f3_12 x y + f3_03 y := by
    intro x y
    simp only [f3_of, sum_fin31_split, packXY_idxX, packXY_idxY, Finset.sum_add_distrib]
    have h21_1 : ∑ i : Fin 24, ∑ j : Fin 24, ∑ s : Fin 7,
        T 0 (idxX i).succ (idxX j).succ (idxY s).succ * x i * x j * y s =
        (1 / 12 : ℝ) * f3_21 x y := by
      simp only [f3_21, pform, hA, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      rw [t3 0 (idxX i).succ (idxX j).succ (idxY s).succ,
        t2 0 (idxX i).succ (idxY s).succ (idxX j).succ]; ring
    have h21_2 : ∑ i : Fin 24, ∑ s : Fin 7, ∑ j : Fin 24,
        T 0 (idxX i).succ (idxY s).succ (idxX j).succ * x i * y s * x j =
        (1 / 12 : ℝ) * f3_21 x y := by
      rw [← h21_1]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_; rw [t3]; ring
    have h21_3 : ∑ s : Fin 7, ∑ i : Fin 24, ∑ j : Fin 24,
        T 0 (idxY s).succ (idxX i).succ (idxX j).succ * y s * x i * x j =
        (1 / 12 : ℝ) * f3_21 x y := by
      rw [← h21_2, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun j _ => ?_; rw [t2]; ring
    have h12_1 : ∑ s : Fin 7, ∑ i : Fin 24, ∑ r : Fin 7,
        T 0 (idxY s).succ (idxX i).succ (idxY r).succ * y s * x i * y r =
        (1 / 12 : ℝ) * f3_12 x y := by
      simp only [f3_12, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun r _ => ?_; rw [t2]; ring
    have h12_2 : ∑ s : Fin 7, ∑ r : Fin 7, ∑ i : Fin 24,
        T 0 (idxY s).succ (idxY r).succ (idxX i).succ * y s * y r * x i =
        (1 / 12 : ℝ) * f3_12 x y := by
      rw [← h12_1]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_; rw [t3]; ring
    have h12_3 : ∑ i : Fin 24, ∑ s : Fin 7, ∑ r : Fin 7,
        T 0 (idxX i).succ (idxY s).succ (idxY r).succ * x i * y s * y r =
        (1 / 12 : ℝ) * f3_12 x y := by simp [f3_12]
    rw [h21_1, h21_2, h21_3, h12_1, h12_2, h12_3]; simp only [f3_30, f3_03]; ring
  have hBgf3 : ∀ x y, ∑ i : Fin 31, Bdiag i * packXY x y i * gf3_of T (packXY x y) i =
      6 * f3_30 x - 2 * f3_21 x y - 10 * f3_12 x y - 18 * f3_03 y := by
    intro x y
    have heul_all : ∑ i : Fin 31, packXY x y i * gf3_of T (packXY x y) i = 3 * f3_of T (packXY x y) := by
      simp only [gf3_of, f3_of, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have heul_x : ∑ i : Fin 24, x i * gf3_of T (packXY x y) (idxX i) =
        3 * f3_30 x + 2 * f3_21 x y + f3_12 x y := by
      set v := packXY x y; set u := packXY x 0
      have hp : ∀ r : ℝ, packXY ((1 + r) • x) y = v + r • u := by
        intro r; funext a; by_cases ha : a.val < 24
        · simp [v, u, packXY, ha]; ring
        · simp [v, u, packXY, ha]
      have hpoly : ∀ r : ℝ,
          (f3_of T v - (f3_30 x + f3_21 x y + f3_12 x y + f3_03 y)) +
          ((∑ a : Fin 31, u a * gf3_of T v a) - (3 * f3_30 x + 2 * f3_21 x y + f3_12 x y)) * r +
          ((12 * ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * u a * u b * v c) -
            (3 * f3_30 x + f3_21 x y)) * r ^ 2 +
          (f3_of T u - f3_30 x) * r ^ 3 = 0 := by
        intro r
        have h1 := hsplit ((1 + r) • x) y; rw [hp r] at h1
        have h3 := symm3_add_smul (S := fun a b c : Fin 31 => T 0 a.succ b.succ c.succ)
          (fun _ _ _ => t2 _ _ _ _) (fun _ _ _ => t3 _ _ _ _) v u r
        have hL : f3_of T (v + r • u) = f3_of T v + r * (∑ a : Fin 31, u a * gf3_of T v a) +
            r ^ 2 * (12 * ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * u a * u b * v c) +
            r ^ 3 * f3_of T u := by
          have hg : ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * u a * v b * v c =
              (1 / 12 : ℝ) * ∑ a : Fin 31, u a * gf3_of T v a := by
            simp only [gf3_of, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
          simp only [f3_of]; rw [h3, hg]; ring
        have s30 : f3_30 ((1 + r) • x) = (1 + r) ^ 3 * f3_30 x := by
          simp only [f3_30, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        have s21 : f3_21 ((1 + r) • x) y = (1 + r) ^ 2 * f3_21 x y := by
          simp only [f3_21, pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have s12 : f3_12 ((1 + r) • x) y = (1 + r) * f3_12 x y := by
          simp only [f3_12, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by ring
        rw [hL, s30, s21, s12] at h1; linarith
      have hc1 := (poly3_zero hpoly).2.1
      have hu : ∑ a : Fin 31, u a * gf3_of T v a = ∑ i : Fin 24, x i * gf3_of T v (idxX i) := by
        rw [sum_fin31_split]; simp [u, packXY_idxX, packXY_idxY]
      rw [hu] at hc1; linarith
    rw [sum_fin31_split] at heul_all ⊢; simp only [packXY_idxX, packXY_idxY] at heul_all ⊢
    have hx : ∑ i : Fin 24, Bdiag (idxX i) * x i * gf3_of T (packXY x y) (idxX i) =
        2 * ∑ i : Fin 24, x i * gf3_of T (packXY x y) (idxX i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Bdiag, idxX, i.isLt]; ring
    have hy : ∑ s : Fin 7, Bdiag (idxY s) * y s * gf3_of T (packXY x y) (idxY s) =
        -6 * ∑ s : Fin 7, y s * gf3_of T (packXY x y) (idxY s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
        have hn : ¬ (24 + s.val < 24) := by omega
        simp [Bdiag, idxY, hn]; ring
    rw [hx, hy]; rw [hsplit] at heul_all; linarith
  have hparts : ∀ x y, f3_03 y = 0 ∧ f3_12 x y = 0 ∧ f3_30 x = 0 := by
    intro x y
    have hpoly : ∀ r : ℝ,
        (-16 * f3_03 y) + (-8 * f3_12 x y) * r + 0 * r ^ 2 + (8 * f3_30 x) * r ^ 3 = 0 := by
      intro r
      have h := hPDE3 (packXY (r • x) y)
      rw [hsplit, hBgf3] at h
      have s30 : f3_30 (r • x) = r ^ 3 * f3_30 x := by
        simp only [f3_30, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have s21 : f3_21 (r • x) y = r ^ 2 * f3_21 x y := by
        simp only [f3_21, pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have s12 : f3_12 (r • x) y = r * f3_12 x y := by
        simp only [f3_12, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by ring
      rw [s30, s21, s12] at h; linarith
    obtain ⟨a0, a1, _, a3⟩ := poly3_zero hpoly
    exact ⟨by linarith, by linarith, by linarith⟩
  have hf3_eq : ∀ x y, f3_of T (packXY x y) = f3_21 x y := fun x y => by
    obtain ⟨a0, a1, a3⟩ := hparts x y; rw [hsplit]; linarith
  refine ⟨hf3_eq, ?_, ?_, fun y => by linarith [(hparts 0 y).1]⟩
  · intro x y i
    set v := packXY x y; set e : Fin 31 → ℝ := Pi.single (idxX i) 1
    have hpoly : ∀ r : ℝ,
        (f3_of T v - f3_21 x y) +
        (gf3_of T v (idxX i) - 16 * ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * x j) * r +
        (12 * (∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * e a * e b * v c) -
          8 * ∑ s : Fin 7, y s * A s i i) * r ^ 2 +
        (f3_of T e) * r ^ 3 = 0 := by
      intro r
      have h := hf3_eq (x + r • Pi.single i 1) y
      have hp : packXY (x + r • Pi.single i 1) y = v + r • e := by
        funext a; by_cases ha : a.val < 24
        · simp only [v, e, packXY, ha, dite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases heq : (⟨a.val, ha⟩ : Fin 24) = i
          · have hae : a = idxX i := by ext; simp [idxX, ← heq]
            rw [heq, hae]; simp
          · have hae : a ≠ idxX i := fun hc => heq (by ext; have := congrArg Fin.val hc; simp [idxX] at this; exact this)
            simp [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hae]
        · have hae : a ≠ idxX i := fun hc => ha (by rw [hc]; exact i.isLt)
          simp [v, e, packXY, ha, Pi.single_eq_of_ne hae]
      rw [hp] at h
      have h3 := symm3_add_smul (S := fun a b c : Fin 31 => T 0 a.succ b.succ c.succ)
        (fun _ _ _ => t2 _ _ _ _) (fun _ _ _ => t3 _ _ _ _) v e r
      have hL : f3_of T (v + r • e) = f3_of T v + r * gf3_of T v (idxX i) +
          r ^ 2 * (12 * ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * e a * e b * v c) +
          r ^ 3 * f3_of T e := by
        have hg : ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * e a * v b * v c =
            (1 / 12 : ℝ) * gf3_of T v (idxX i) := by
          rw [Finset.sum_eq_single (idxX i) (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
          simp only [e, Pi.single_eq_same, gf3_of, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
        simp only [f3_of]; rw [h3, hg]; ring
      have hR : f3_21 (x + r • Pi.single i 1) y =
          f3_21 x y + r * (16 * ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * x j) +
          r ^ 2 * (8 * ∑ s : Fin 7, y s * A s i i) := by
        simp only [f3_21, pform, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hper : ∀ s : Fin 7,
            ∑ a, ∑ b, A s a b * (x a + r * (Pi.single i (1 : ℝ) : Fin 24 → ℝ) a) *
              (x b + r * (Pi.single i (1 : ℝ) : Fin 24 → ℝ) b) =
            (∑ a, ∑ b, A s a b * x a * x b) + 2 * r * (∑ b, A s i b * x b) + r ^ 2 * A s i i := by
          intro s; set ei : Fin 24 → ℝ := Pi.single i 1
          have e1 : ∑ a, ∑ b, A s a b * ei a * x b = ∑ b, A s i b * x b := by
            rw [Finset.sum_eq_single i (fun a _ ha => by simp [ei, Pi.single_eq_of_ne ha]) (by simp)]; simp [ei]
          have e2 : ∑ a, ∑ b, A s a b * x a * ei b = ∑ b, A s i b * x b := by
            rw [Finset.sum_comm, Finset.sum_eq_single i (fun b _ hb => by simp [ei, Pi.single_eq_of_ne hb]) (by simp)]
            refine Finset.sum_congr rfl fun a _ => by simp [ei, hAT s i a]
          have e3 : ∑ a, ∑ b, A s a b * ei a * ei b = A s i i := by
            rw [Finset.sum_eq_single i (fun a _ ha => by simp [ei, Pi.single_eq_of_ne ha]) (by simp)]
            rw [Finset.sum_eq_single i (fun b _ hb => by simp [ei, Pi.single_eq_of_ne hb]) (by simp)]; simp [ei]
          have hex : ∑ a, ∑ b, A s a b * (x a + r * ei a) * (x b + r * ei b) =
              (∑ a, ∑ b, A s a b * x a * x b) + r * ((∑ a, ∑ b, A s a b * ei a * x b) +
                (∑ a, ∑ b, A s a b * x a * ei b)) + r ^ 2 * ∑ a, ∑ b, A s a b * ei a * ei b := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          rw [hex, e1, e2, e3]; ring
        simp_rw [hper, mul_add, Finset.sum_add_distrib]
        have s1 : 8 * ∑ s : Fin 7, y s * (2 * r * ∑ j : Fin 24, A s i j * x j) =
            r * (16 * ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * x j) := by
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        have s2 : 8 * ∑ s : Fin 7, y s * (r ^ 2 * A s i i) = r ^ 2 * (8 * ∑ s : Fin 7, y s * A s i i) := by
          simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        rw [mul_add, mul_add, s1, s2]
      rw [hL, hR] at h; linarith
    linarith [(poly3_zero hpoly).2.1]
  · intro x y s
    set v := packXY x y; set e : Fin 31 → ℝ := Pi.single (idxY s) 1
    have hpoly : ∀ r : ℝ,
        (f3_of T v - f3_21 x y) +
        (gf3_of T v (idxY s) - 8 * pform A s x) * r +
        (12 * ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * e a * e b * v c) * r ^ 2 +
        (f3_of T e) * r ^ 3 = 0 := by
      intro r
      have h := hf3_eq x (y + r • Pi.single s 1)
      have hp : packXY x (y + r • Pi.single s 1) = v + r • e := by
        funext a; by_cases ha : a.val < 24
        · have hae : a ≠ idxY s := fun hc => by rw [hc] at ha; dsimp [idxY] at ha; omega
          simp [v, e, packXY, ha, Pi.single_eq_of_ne hae]
        · simp only [v, e, packXY, ha, dite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases heq : (⟨a.val - 24, by omega⟩ : Fin 7) = s
          · have hae : a = idxY s := by ext; simp only [idxY]; have := congrArg Fin.val heq; dsimp at this; omega
            rw [heq, hae]; simp
          · have hae : a ≠ idxY s := fun hc => heq (by ext; have := congrArg Fin.val hc; simp only [idxY] at this; dsimp; omega)
            simp [Pi.single_eq_of_ne heq, Pi.single_eq_of_ne hae]
      rw [hp] at h
      have h3 := symm3_add_smul (S := fun a b c : Fin 31 => T 0 a.succ b.succ c.succ)
        (fun _ _ _ => t2 _ _ _ _) (fun _ _ _ => t3 _ _ _ _) v e r
      have hL : f3_of T (v + r • e) = f3_of T v + r * gf3_of T v (idxY s) +
          r ^ 2 * (12 * ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * e a * e b * v c) +
          r ^ 3 * f3_of T e := by
        have hg : ∑ a : Fin 31, ∑ b : Fin 31, ∑ c : Fin 31, T 0 a.succ b.succ c.succ * e a * v b * v c =
            (1 / 12 : ℝ) * gf3_of T v (idxY s) := by
          rw [Finset.sum_eq_single (idxY s) (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
          simp only [e, Pi.single_eq_same, gf3_of, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
        simp only [f3_of]; rw [h3, hg]; ring
      have hR : f3_21 x (y + r • Pi.single s 1) = f3_21 x y + r * (8 * pform A s x) := by
        simp only [f3_21, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsing : ∑ u : Fin 7, (r * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) u) * pform A u x = r * pform A s x := by
          rw [Finset.sum_eq_single s (fun u _ hu => by simp [Pi.single_eq_of_ne hu]) (by simp)]; simp
        have : ∑ u : Fin 7, (y u + r * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) u) * pform A u x =
            (∑ u, y u * pform A u x) + ∑ u, (r * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) u) * pform A u x := by
          simp only [add_mul, Finset.sum_add_distrib]
        rw [this, hsing]; ring
      rw [hL, hR] at h; linarith
    linarith [(poly3_zero hpoly).2.1]

private lemma ot_tr_A {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    {A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hL : ∀ z : Fin 32 → ℝ, ∑ a, ∑ c, ∑ d, T a a c d * z c * z d = 2 * ∑ a, z a * z a)
    (h000i : ∀ i : Fin 31, T 0 0 0 i.succ = 0)
    (hA : ∀ s i j, A s i j = 3 / 2 * T 0 (idxY s).succ (idxX i).succ (idxX j).succ)
    (hf3_03 : ∀ y : Fin 7 → ℝ, ∑ s : Fin 7, ∑ r : Fin 7, ∑ u : Fin 7,
      T 0 (idxY s).succ (idxY r).succ (idxY u).succ * y s * y r * y u = 0)
    (s : Fin 7) : (A s).trace = 0 := by
  have hT_0rrs : ∀ r : Fin 7, T 0 (idxY r).succ (idxY r).succ (idxY s).succ = 0 := by
    intro r
    have hpoly : ∀ t : ℝ,
        (∑ a, ∑ b, ∑ c, T 0 (idxY a).succ (idxY b).succ (idxY c).succ *
          (Pi.single r (1 : ℝ) : Fin 7 → ℝ) a * (Pi.single r (1 : ℝ) : Fin 7 → ℝ) b * (Pi.single r (1 : ℝ) : Fin 7 → ℝ) c) +
        (3 * T 0 (idxY s).succ (idxY r).succ (idxY r).succ) * t +
        (3 * T 0 (idxY s).succ (idxY s).succ (idxY r).succ) * t ^ 2 +
        (T 0 (idxY s).succ (idxY s).succ (idxY s).succ) * t ^ 3 = 0 := by
      intro t
      have h := hf3_03 (Pi.single r 1 + t • Pi.single s 1)
      rw [symm3_add_smul (S := fun a b c => T 0 (idxY a).succ (idxY b).succ (idxY c).succ)
        (fun _ _ _ => t2 _ _ _ _) (fun _ _ _ => t3 _ _ _ _)] at h
      have e1 : ∑ a, ∑ b, ∑ c, T 0 (idxY a).succ (idxY b).succ (idxY c).succ *
          (Pi.single s (1 : ℝ) : Fin 7 → ℝ) a * (Pi.single r (1 : ℝ) : Fin 7 → ℝ) b * (Pi.single r (1 : ℝ) : Fin 7 → ℝ) c =
          T 0 (idxY s).succ (idxY r).succ (idxY r).succ := by
        rw [Finset.sum_eq_single s (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
        rw [Finset.sum_eq_single r (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
        rw [Finset.sum_eq_single r (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]; simp
      have e2 : ∑ a, ∑ b, ∑ c, T 0 (idxY a).succ (idxY b).succ (idxY c).succ *
          (Pi.single s (1 : ℝ) : Fin 7 → ℝ) a * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) b * (Pi.single r (1 : ℝ) : Fin 7 → ℝ) c =
          T 0 (idxY s).succ (idxY s).succ (idxY r).succ := by
        rw [Finset.sum_eq_single s (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
        rw [Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
        rw [Finset.sum_eq_single r (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]; simp
      have e3 : ∑ a, ∑ b, ∑ c, T 0 (idxY a).succ (idxY b).succ (idxY c).succ *
          (Pi.single s (1 : ℝ) : Fin 7 → ℝ) a * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) b * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) c =
          T 0 (idxY s).succ (idxY s).succ (idxY s).succ := by
        rw [Finset.sum_eq_single s (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
        rw [Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
        rw [Finset.sum_eq_single s (fun c _ hc => by simp [Pi.single_eq_of_ne hc]) (by simp)]; simp
      rw [e1, e2, e3] at h; linarith
    have hc1 := (poly3_zero hpoly).2.1
    have hsw : T 0 (idxY r).succ (idxY r).succ (idxY s).succ = T 0 (idxY s).succ (idxY r).succ (idxY r).succ := by
      rw [t3 0 (idxY r).succ (idxY r).succ (idxY s).succ, t2 0 (idxY r).succ (idxY s).succ (idxY r).succ]
    linarith
  set e0 : Fin 32 → ℝ := Pi.single 0 1
  set es : Fin 32 → ℝ := Pi.single (idxY s).succ 1
  have hpoly : ∀ t : ℝ,
      ((∑ a, T a a (idxY s).succ (idxY s).succ) - 2) +
      (2 * ∑ a, T a a 0 (idxY s).succ) * t +
      ((∑ a, T a a 0 0) - 2) * t ^ 2 = 0 := by
    intro t
    have h := hL (es + t • e0)
    have hne : (idxY s).succ ≠ (0 : Fin 32) := Fin.succ_ne_zero _
    have hnorm : ∑ a : Fin 32, (es + t • e0) a * (es + t • e0) a = 1 + t ^ 2 := by
      have s1 : ∑ a, es a * es a = 1 := by simp [es, Pi.single_apply]
      have s2 : ∑ a, e0 a * e0 a = 1 := by simp [e0, Pi.single_apply]
      have s3 : ∑ a, es a * e0 a = 0 := by
        rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [e0, Pi.single_eq_of_ne ha]) (by simp)]
        simp [es, e0, Pi.single_eq_of_ne hne.symm]
      have hex : ∑ a, (es a + t * e0 a) * (es a + t * e0 a) =
          (∑ a, es a * es a) + 2 * t * (∑ a, es a * e0 a) + t ^ 2 * ∑ a, e0 a * e0 a := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, s1, s2, s3] using by ring
    have hlhs : ∑ a, ∑ c, ∑ d, T a a c d * (es + t • e0) c * (es + t • e0) d =
        (∑ a, T a a (idxY s).succ (idxY s).succ) + t * (2 * ∑ a, T a a 0 (idxY s).succ) +
        t ^ 2 * ∑ a, T a a 0 0 := by
      have hper : ∀ a : Fin 32, ∑ c, ∑ d, T a a c d * (es c + t * e0 c) * (es d + t * e0 d) =
          T a a (idxY s).succ (idxY s).succ + 2 * t * T a a 0 (idxY s).succ + t ^ 2 * T a a 0 0 := by
        intro a
        have p1 : ∑ c, ∑ d, T a a c d * es c * es d = T a a (idxY s).succ (idxY s).succ := by
          rw [Finset.sum_eq_single (idxY s).succ (fun c _ hc => by simp [es, Pi.single_eq_of_ne hc]) (by simp)]
          rw [Finset.sum_eq_single (idxY s).succ (fun d _ hd => by simp [es, Pi.single_eq_of_ne hd]) (by simp)]; simp [es]
        have p2 : ∑ c, ∑ d, T a a c d * e0 c * es d = T a a 0 (idxY s).succ := by
          rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [e0, Pi.single_eq_of_ne hc]) (by simp)]
          rw [Finset.sum_eq_single (idxY s).succ (fun d _ hd => by simp [es, Pi.single_eq_of_ne hd]) (by simp)]; simp [e0, es]
        have p3 : ∑ c, ∑ d, T a a c d * es c * e0 d = T a a 0 (idxY s).succ := by
          rw [Finset.sum_eq_single (idxY s).succ (fun c _ hc => by simp [es, Pi.single_eq_of_ne hc]) (by simp)]
          rw [Finset.sum_eq_single 0 (fun d _ hd => by simp [e0, Pi.single_eq_of_ne hd]) (by simp)]; simp [e0, es, t3]
        have p4 : ∑ c, ∑ d, T a a c d * e0 c * e0 d = T a a 0 0 := by
          rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [e0, Pi.single_eq_of_ne hc]) (by simp)]
          rw [Finset.sum_eq_single 0 (fun d _ hd => by simp [e0, Pi.single_eq_of_ne hd]) (by simp)]; simp [e0]
        have hex : ∑ c, ∑ d, T a a c d * (es c + t * e0 c) * (es d + t * e0 d) =
            (∑ c, ∑ d, T a a c d * es c * es d) +
            t * ((∑ c, ∑ d, T a a c d * e0 c * es d) + (∑ c, ∑ d, T a a c d * es c * e0 d)) +
            t ^ 2 * ∑ c, ∑ d, T a a c d * e0 c * e0 d := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hex, p1, p2, p3, p4]; ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hper, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hnorm, hlhs] at h; linarith
  have hc1 := (poly2_zero hpoly).2.1
  rw [sum_fin32_cons, sum_fin31_split] at hc1
  have h0 : T 0 0 0 (idxY s).succ = 0 := h000i (idxY s)
  have hy : ∑ r : Fin 7, T (idxY r).succ (idxY r).succ 0 (idxY s).succ = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [symm_ac t1 t2 (idxY r).succ (idxY r).succ 0 (idxY s).succ, hT_0rrs r]
  have hx : ∑ i : Fin 24, T (idxX i).succ (idxX i).succ 0 (idxY s).succ = (2 / 3 : ℝ) * (A s).trace := by
    simp only [Matrix.trace, Matrix.diag, hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symm_ac t1 t2 0 (idxY s).succ (idxX i).succ (idxX i).succ,
      symm_bd t2 t3 (idxX i).succ (idxY s).succ 0 (idxX i).succ]; ring
  rw [h0, hy, hx] at hc1; linarith

private lemma ot_f4_scale {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c) (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) (r : ℝ) :
    f4_of T (packXY (r • x) y) =
      r ^ 4 * f4_40_of T x + r ^ 3 * f4_31_of T x y +
      r ^ 2 * f4_22_of T x y + r * f4_13_of T x y + f4_04_of T y := by
  have hbase : ∀ x' : Fin 24 → ℝ, f4_of T (packXY x' y) =
      f4_40_of T x' + f4_31_of T x' y + f4_22_of T x' y + f4_13_of T x' y + f4_04_of T y := by
    intro x'
    simp only [f4_of, sum_fin31_split, packXY_idxX, packXY_idxY, Finset.sum_add_distrib]
    have h31_a : ∑ s : Fin 7, ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24,
        T (idxY s).succ (idxX i).succ (idxX j).succ (idxX k).succ * y s * x' i * x' j * x' k =
        (1 / 4 : ℝ) * f4_31_of T x' y := by
      simp only [f4_31_of, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have h31_b : ∑ i : Fin 24, ∑ s : Fin 7, ∑ j : Fin 24, ∑ k : Fin 24,
        T (idxX i).succ (idxY s).succ (idxX j).succ (idxX k).succ * x' i * y s * x' j * x' k =
        (1 / 4 : ℝ) * f4_31_of T x' y := by
      rw [← h31_a, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_; rw [t1]; ring
    have h31_c : ∑ i : Fin 24, ∑ j : Fin 24, ∑ s : Fin 7, ∑ k : Fin 24,
        T (idxX i).succ (idxX j).succ (idxY s).succ (idxX k).succ * x' i * x' j * y s * x' k =
        (1 / 4 : ℝ) * f4_31_of T x' y := by
      rw [← h31_b]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_; rw [t2]; ring
    have h31_d : ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24, ∑ s : Fin 7,
        T (idxX i).succ (idxX j).succ (idxX k).succ (idxY s).succ * x' i * x' j * x' k * y s =
        (1 / 4 : ℝ) * f4_31_of T x' y := by
      rw [← h31_c]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_; rw [t3]; ring
    have h22_0 : ∑ i : Fin 24, ∑ j : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7,
        T (idxX i).succ (idxX j).succ (idxY s).succ (idxY u).succ * x' i * x' j * y s * y u =
        (1 / 6 : ℝ) * f4_22_of T x' y := by simp [f4_22_of]
    have h22_1 : ∑ i : Fin 24, ∑ s : Fin 7, ∑ j : Fin 24, ∑ u : Fin 7,
        T (idxX i).succ (idxY s).succ (idxX j).succ (idxY u).succ * x' i * y s * x' j * y u =
        (1 / 6 : ℝ) * f4_22_of T x' y := by
      rw [← h22_0]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun u _ => ?_; rw [t2]; ring
    have h22_2 : ∑ i : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7, ∑ j : Fin 24,
        T (idxX i).succ (idxY s).succ (idxY u).succ (idxX j).succ * x' i * y s * y u * x' j =
        (1 / 6 : ℝ) * f4_22_of T x' y := by
      rw [← h22_1]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_; rw [t3]; ring
    have h22_3 : ∑ s : Fin 7, ∑ i : Fin 24, ∑ j : Fin 24, ∑ u : Fin 7,
        T (idxY s).succ (idxX i).succ (idxX j).succ (idxY u).succ * y s * x' i * x' j * y u =
        (1 / 6 : ℝ) * f4_22_of T x' y := by
      rw [← h22_1, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_; rw [t1]; ring
    have h22_4 : ∑ s : Fin 7, ∑ i : Fin 24, ∑ u : Fin 7, ∑ j : Fin 24,
        T (idxY s).succ (idxX i).succ (idxY u).succ (idxX j).succ * y s * x' i * y u * x' j =
        (1 / 6 : ℝ) * f4_22_of T x' y := by
      rw [← h22_3]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_; rw [t3]; ring
    have h22_5 : ∑ s : Fin 7, ∑ u : Fin 7, ∑ i : Fin 24, ∑ j : Fin 24,
        T (idxY s).succ (idxY u).succ (idxX i).succ (idxX j).succ * y s * y u * x' i * x' j =
        (1 / 6 : ℝ) * f4_22_of T x' y := by
      rw [← h22_4]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun j _ => ?_; rw [t2]; ring
    have h13_0 : ∑ i : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7,
        T (idxX i).succ (idxY s).succ (idxY u).succ (idxY w).succ * x' i * y s * y u * y w =
        (1 / 4 : ℝ) * f4_13_of T x' y := by simp [f4_13_of]
    have h13_1 : ∑ s : Fin 7, ∑ i : Fin 24, ∑ u : Fin 7, ∑ w : Fin 7,
        T (idxY s).succ (idxX i).succ (idxY u).succ (idxY w).succ * y s * x' i * y u * y w =
        (1 / 4 : ℝ) * f4_13_of T x' y := by
      rw [← h13_0, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_; rw [t1]; ring
    have h13_2 : ∑ s : Fin 7, ∑ u : Fin 7, ∑ i : Fin 24, ∑ w : Fin 7,
        T (idxY s).succ (idxY u).succ (idxX i).succ (idxY w).succ * y s * y u * x' i * y w =
        (1 / 4 : ℝ) * f4_13_of T x' y := by
      rw [← h13_1]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun w _ => ?_; rw [t2]; ring
    have h13_3 : ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7, ∑ i : Fin 24,
        T (idxY s).succ (idxY u).succ (idxY w).succ (idxX i).succ * y s * y u * y w * x' i =
        (1 / 4 : ℝ) * f4_13_of T x' y := by
      rw [← h13_2]; refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_; rw [t3]; ring
    rw [h31_a, h31_b, h31_c, h31_d, h22_0, h22_1, h22_2, h22_3, h22_4, h22_5,
      h13_0, h13_1, h13_2, h13_3]; simp only [f4_40_of, f4_04_of]; ring
  rw [hbase (r • x)]
  have s40 : f4_40_of T (r • x) = r ^ 4 * f4_40_of T x := by
    simp only [f4_40_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have s31 : f4_31_of T (r • x) y = r ^ 3 * f4_31_of T x y := by
    simp only [f4_31_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have s22 : f4_22_of T (r • x) y = r ^ 2 * f4_22_of T x y := by
    simp only [f4_22_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
  have s13 : f4_13_of T (r • x) y = r * f4_13_of T x y := by
    simp only [f4_13_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
  rw [s40, s31, s22, s13]

private lemma ot_f4_vals {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hPDE2 : ∀ v, 4 * f2_of v ^ 2 + (∑ i : Fin 31, gf3_of T v i ^ 2) +
        4 * ∑ i : Fin 31, Bdiag i * v i * gf4_of T v i = 48 * (∑ i, v i * v i) ^ 2)
    {A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ}
    (hgf3_x : ∀ x y i, gf3_of T (packXY x y) (idxX i) = 16 * ∑ s : Fin 7, y s * ∑ j, A s i j * x j)
    (hgf3_y : ∀ x y s, gf3_of T (packXY x y) (idxY s) = 8 * pform A s x)
    (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) :
    f4_40_of T x = (∑ i, x i * x i) ^ 2 - 2 * ∑ s, pform A s x ^ 2 ∧
    f4_22_of T x y = -6 * (∑ i, x i * x i) * (∑ s, y s * y s) +
      8 * ∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2 ∧
    f4_13_of T x y = 0 ∧
    f4_04_of T y = (∑ s, y s * y s) ^ 2 := by
  have hBgf4 : ∀ x' : Fin 24 → ℝ, ∑ i : Fin 31, Bdiag i * packXY x' y i * gf4_of T (packXY x' y) i =
      8 * f4_40_of T x' - 8 * f4_22_of T x' y - 16 * f4_13_of T x' y - 24 * f4_04_of T y := by
    intro x'
    have heul_all : ∑ i : Fin 31, packXY x' y i * gf4_of T (packXY x' y) i = 4 * f4_of T (packXY x' y) := by
      simp only [gf4_of, f4_of, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have heul_x : ∑ i : Fin 24, x' i * gf4_of T (packXY x' y) (idxX i) =
        4 * f4_40_of T x' + 3 * f4_31_of T x' y + 2 * f4_22_of T x' y + f4_13_of T x' y := by
      set v := packXY x' y; set u := packXY x' 0
      set S : Fin 31 → Fin 31 → Fin 31 → Fin 31 → ℝ := fun a b c d => T a.succ b.succ c.succ d.succ
      have hp : ∀ r : ℝ, packXY ((1 + r) • x') y = v + r • u := by
        intro r; funext a; by_cases ha : a.val < 24
        · simp [v, u, packXY, ha]; ring
        · simp [v, u, packXY, ha]
      have hpoly : ∀ r : ℝ,
          (f4_of T v - (f4_40_of T x' + f4_31_of T x' y + f4_22_of T x' y + f4_13_of T x' y + f4_04_of T y)) +
          ((∑ i : Fin 31, u i * gf4_of T v i) - (4 * f4_40_of T x' + 3 * f4_31_of T x' y + 2 * f4_22_of T x' y + f4_13_of T x' y)) * r +
          ((6 * ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * v c * v d) - (6 * f4_40_of T x' + 3 * f4_31_of T x' y + f4_22_of T x' y)) * r ^ 2 +
          ((4 * ∑ a, ∑ b, ∑ c, ∑ d, S a b c d * u a * u b * u c * v d) - (4 * f4_40_of T x' + f4_31_of T x' y)) * r ^ 3 +
          (f4_of T u - f4_40_of T x') * r ^ 4 = 0 := by
        intro r
        have h1 := ot_f4_scale t1 t2 t3 x' y (1 + r); rw [hp r] at h1
        have h4 := symm4_add_smul (S := S) (fun _ _ _ _ => t1 _ _ _ _) (fun _ _ _ _ => t2 _ _ _ _)
          (fun _ _ _ _ => t3 _ _ _ _) v u r
        have hq_eq : ∀ z, f4_of T z = quartic S z := fun _ => rfl
        have hg_eq : ∑ a : Fin 31, qgrad S v a * u a = (1 / 4 : ℝ) * ∑ a : Fin 31, u a * gf4_of T v a := by
          simp only [qgrad, gf4_of, S, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
        rw [hq_eq, h4, ← hq_eq, ← hq_eq, hg_eq] at h1; linarith
      have hc1 := (poly4_zero hpoly).2.1
      have hu : ∑ a : Fin 31, u a * gf4_of T v a = ∑ i : Fin 24, x' i * gf4_of T v (idxX i) := by
        rw [sum_fin31_split]; simp [u, packXY_idxX, packXY_idxY]
      rw [hu] at hc1; linarith
    have hf4_1 := ot_f4_scale t1 t2 t3 x' y 1; simp only [one_smul, one_pow, one_mul] at hf4_1
    rw [sum_fin31_split] at heul_all ⊢; simp only [packXY_idxX, packXY_idxY] at heul_all ⊢
    have hx : ∑ i : Fin 24, Bdiag (idxX i) * x' i * gf4_of T (packXY x' y) (idxX i) =
        2 * ∑ i : Fin 24, x' i * gf4_of T (packXY x' y) (idxX i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Bdiag, idxX, i.isLt]; ring
    have hy : ∑ s : Fin 7, Bdiag (idxY s) * y s * gf4_of T (packXY x' y) (idxY s) =
        -6 * ∑ s : Fin 7, y s * gf4_of T (packXY x' y) (idxY s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by
        have hn : ¬ (24 + s.val < 24) := by omega
        simp [Bdiag, idxY, hn]; ring
    rw [hx, hy]; linarith
  set nx := ∑ i, x i * x i; set ny := ∑ s, y s * y s
  set sumP2 := ∑ s : Fin 7, pform A s x ^ 2
  set sumAx2 := ∑ i : Fin 24, (∑ s, y s * ∑ j, A s i j * x j) ^ 2
  have hpoly : ∀ r : ℝ,
      (96 * ny ^ 2 - 96 * f4_04_of T y) +
      (-64 * f4_13_of T x y) * r +
      (-192 * nx * ny + 256 * sumAx2 - 32 * f4_22_of T x y) * r ^ 2 +
      0 * r ^ 3 +
      (-32 * nx ^ 2 + 64 * sumP2 + 32 * f4_40_of T x) * r ^ 4 = 0 := by
    intro r
    have h := hPDE2 (packXY (r • x) y); rw [ot_f2_xy, hBgf4] at h
    have hnx : ∑ i : Fin 24, (r • x) i * (r • x) i = r ^ 2 * nx := by
      simp only [nx, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hnv : ∑ i : Fin 31, packXY (r • x) y i * packXY (r • x) y i = r ^ 2 * nx + ny := by
      rw [sum_fin31_split]; simp only [packXY_idxX, packXY_idxY, hnx, ny]
    have hgf3_sq : ∑ i : Fin 31, gf3_of T (packXY (r • x) y) i ^ 2 =
        256 * r ^ 2 * sumAx2 + 64 * r ^ 4 * sumP2 := by
      rw [sum_fin31_split]; simp_rw [hgf3_x, hgf3_y]
      have h1 : ∑ i : Fin 24, (16 * ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * (r • x) j) ^ 2 = 256 * r ^ 2 * sumAx2 := by
        simp only [sumAx2, Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have : ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * (r * x j) = r * ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      have h2 : ∑ s : Fin 7, (8 * pform A s (r • x)) ^ 2 = 64 * r ^ 4 * sumP2 := by
        simp only [sumP2, pform, Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        have : ∑ i : Fin 24, ∑ j : Fin 24, A s i j * (r * x i) * (r * x j) = r ^ 2 * ∑ i : Fin 24, ∑ j : Fin 24, A s i j * x i * x j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
      rw [h1, h2]
    have s40 : f4_40_of T (r • x) = r ^ 4 * f4_40_of T x := by
      simp only [f4_40_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have s22 : f4_22_of T (r • x) y = r ^ 2 * f4_22_of T x y := by
      simp only [f4_22_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
    have s13 : f4_13_of T (r • x) y = r * f4_13_of T x y := by
      simp only [f4_13_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hnx, hnv, hgf3_sq, s40, s22, s13] at h; linarith
  obtain ⟨c0, c1, c2, _, c4⟩ := poly4_zero hpoly
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma ot_gf4_comps {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    {A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ}
    {Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hAT : ∀ s, (A s).transpose = A s)
    (hQ : ∀ s i j k, Q s i j k = 1 / 2 * T (idxY s).succ (idxX i).succ (idxX j).succ (idxX k).succ)
    (hf4_40 : ∀ x, f4_40_of T x = (∑ i, x i * x i) ^ 2 - 2 * ∑ s, pform A s x ^ 2)
    (hf4_22 : ∀ x y, f4_22_of T x y = -6 * (∑ i, x i * x i) * (∑ s, y s * y s) +
      8 * ∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2)
    (hf4_13 : ∀ x y, f4_13_of T x y = 0)
    (hf4_04 : ∀ y, f4_04_of T y = (∑ s, y s * y s) ^ 2)
    (x : Fin 24 → ℝ) (y : Fin 7 → ℝ) :
    let Ay := Ay_of A y
    let nx := ∑ i, x i * x i
    let ny := ∑ s, y s * y s
    let cx1 : Fin 24 → ℝ := fun i => -12 * ny * x i + 16 * ∑ j, (Ay * Ay) i j * x j
    let cx2 : Fin 24 → ℝ := fun i => 8 * ∑ a, y a * gqform Q a x i
    let cx3 : Fin 24 → ℝ := fun i => 4 * nx * x i - 8 * ∑ s, pform A s x * ∑ j, A s i j * x j
    let cy0 : Fin 7 → ℝ := fun s => 4 * ny * y s
    let cy2 : Fin 7 → ℝ := fun s => -12 * nx * y s + 16 * ∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)
    let cy3 : Fin 7 → ℝ := fun s => 8 * qform Q s x
    (∀ (r : ℝ) (i : Fin 24), gf4_of T (packXY (r • x) y) (idxX i) = r * cx1 i + r ^ 2 * cx2 i + r ^ 3 * cx3 i) ∧
    (∀ (r : ℝ) (s : Fin 7), gf4_of T (packXY (r • x) y) (idxY s) = cy0 s + r ^ 2 * cy2 s + r ^ 3 * cy3 s) := by
  intro Ay nx ny cx1 cx2 cx3 cy0 cy2 cy3
  have hAyT : Ay.transpose = Ay := by
    simp only [Ay, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hAy_apply : ∀ i j, Ay i j = ∑ s, y s * A s i j := fun i j => by
    simp [Ay, Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hAyx_eq : ∀ (x' : Fin 24 → ℝ) (i : Fin 24), ∑ s, y s * ∑ j, A s i j * x' j = ∑ j, Ay i j * x' j := by
    intro x' i; simp_rw [hAy_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have hgf4_scale : ∀ (r : ℝ) (a : Fin 31),
      gf4_of T (packXY (r • x) y) a =
      (4 * ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7, T a.succ (idxY s).succ (idxY u).succ (idxY w).succ * y s * y u * y w) +
      r * (12 * ∑ j : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7, T a.succ (idxX j).succ (idxY s).succ (idxY u).succ * x j * y s * y u) +
      r ^ 2 * (12 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ s : Fin 7, T a.succ (idxX j).succ (idxX k).succ (idxY s).succ * x j * x k * y s) +
      r ^ 3 * (4 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24, T a.succ (idxX j).succ (idxX k).succ (idxX l).succ * x j * x k * x l) := by
    intro r a
    have hp : packXY (r • x) y = packXY 0 y + r • packXY x 0 := by
      funext b; by_cases hb : b.val < 24 <;> simp [packXY, hb]
    rw [hp]
    have h3 := symm3_add_smul (S := fun b c d : Fin 31 => T a.succ b.succ c.succ d.succ)
      (fun _ _ _ => t2 _ _ _ _) (fun _ _ _ => t3 _ _ _ _) (packXY 0 y) (packXY x 0) r
    have h0 : ∑ b : Fin 31, ∑ c : Fin 31, ∑ d : Fin 31, T a.succ b.succ c.succ d.succ *
        packXY 0 y b * packXY 0 y c * packXY 0 y d =
        ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7, T a.succ (idxY s).succ (idxY u).succ (idxY w).succ * y s * y u * y w := by
      simp [sum_fin31_split, packXY_idxX, packXY_idxY]
    have h1 : ∑ b : Fin 31, ∑ c : Fin 31, ∑ d : Fin 31, T a.succ b.succ c.succ d.succ *
        packXY x 0 b * packXY 0 y c * packXY 0 y d =
        ∑ j : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7, T a.succ (idxX j).succ (idxY s).succ (idxY u).succ * x j * y s * y u := by
      simp [sum_fin31_split, packXY_idxX, packXY_idxY]
    have h2 : ∑ b : Fin 31, ∑ c : Fin 31, ∑ d : Fin 31, T a.succ b.succ c.succ d.succ *
        packXY x 0 b * packXY x 0 c * packXY 0 y d =
        ∑ j : Fin 24, ∑ k : Fin 24, ∑ s : Fin 7, T a.succ (idxX j).succ (idxX k).succ (idxY s).succ * x j * x k * y s := by
      simp [sum_fin31_split, packXY_idxX, packXY_idxY]
    have h3' : ∑ b : Fin 31, ∑ c : Fin 31, ∑ d : Fin 31, T a.succ b.succ c.succ d.succ *
        packXY x 0 b * packXY x 0 c * packXY x 0 d =
        ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24, T a.succ (idxX j).succ (idxX k).succ (idxX l).succ * x j * x k * x l := by
      simp [sum_fin31_split, packXY_idxX, packXY_idxY]
    simp only [gf4_of]; rw [h3, h0, h1, h2, h3']; ring
  -- 1. cx0 = 0
  have hcx0 : ∀ i : Fin 24, 4 * ∑ s : Fin 7, ∑ u : Fin 7, ∑ w : Fin 7,
      T (idxX i).succ (idxY s).succ (idxY u).succ (idxY w).succ * y s * y u * y w = 0 := by
    intro i; have h := hf4_13 (Pi.single i 1) y
    simp only [f4_13_of] at h
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)] at h
    simpa only [Pi.single_eq_same, mul_one] using h
  -- 2. cx1
  have hcx1 : ∀ i : Fin 24, 12 * ∑ j : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7,
      T (idxX i).succ (idxX j).succ (idxY s).succ (idxY u).succ * x j * y s * y u = cx1 i := by
    intro i; set e : Fin 24 → ℝ := Pi.single i 1
    have hpoly : ∀ t : ℝ,
        (f4_22_of T x y - (-6 * nx * ny + 8 * ∑ a, (∑ s, y s * ∑ b, A s a b * x b) ^ 2)) +
        ((12 * ∑ j : Fin 24, ∑ s : Fin 7, ∑ u : Fin 7,
            T (idxX i).succ (idxX j).succ (idxY s).succ (idxY u).succ * x j * y s * y u) - cx1 i) * t +
        ((6 * ∑ s : Fin 7, ∑ u : Fin 7, T (idxX i).succ (idxX i).succ (idxY s).succ (idxY u).succ * y s * y u) -
          (-6 * ny + 8 * ∑ a : Fin 24, Ay a i ^ 2)) * t ^ 2 = 0 := by
      intro t; have h := hf4_22 (x + t • e) y
      have hL : f4_22_of T (x + t • e) y = f4_22_of T x y +
          t * (12 * ∑ j, ∑ s, ∑ u, T (idxX i).succ (idxX j).succ (idxY s).succ (idxY u).succ * x j * y s * y u) +
          t ^ 2 * (6 * ∑ s, ∑ u, T (idxX i).succ (idxX i).succ (idxY s).succ (idxY u).succ * y s * y u) := by
        have p1 : ∑ a, ∑ b, ∑ s, ∑ u, T (idxX a).succ (idxX b).succ (idxY s).succ (idxY u).succ *
            e a * x b * y s * y u = ∑ b, ∑ s, ∑ u, T (idxX i).succ (idxX b).succ (idxY s).succ (idxY u).succ * x b * y s * y u := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
        have p2 : ∑ a, ∑ b, ∑ s, ∑ u, T (idxX a).succ (idxX b).succ (idxY s).succ (idxY u).succ *
            x a * e b * y s * y u = ∑ b, ∑ s, ∑ u, T (idxX i).succ (idxX b).succ (idxY s).succ (idxY u).succ * x b * y s * y u := by
          rw [← p1, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_; rw [t1]; ring
        have p3 : ∑ a, ∑ b, ∑ s, ∑ u, T (idxX a).succ (idxX b).succ (idxY s).succ (idxY u).succ *
            e a * e b * y s * y u = ∑ s, ∑ u, T (idxX i).succ (idxX i).succ (idxY s).succ (idxY u).succ * y s * y u := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
          rw [Finset.sum_eq_single i (fun b _ hb => by simp [e, Pi.single_eq_of_ne hb]) (by simp)]; simp [e]
        have hex : f4_22_of T (x + t • e) y = f4_22_of T x y +
            6 * t * ((∑ a, ∑ b, ∑ s, ∑ u, T (idxX a).succ (idxX b).succ (idxY s).succ (idxY u).succ * e a * x b * y s * y u) +
              (∑ a, ∑ b, ∑ s, ∑ u, T (idxX a).succ (idxX b).succ (idxY s).succ (idxY u).succ * x a * e b * y s * y u)) +
            6 * t ^ 2 * ∑ a, ∑ b, ∑ s, ∑ u, T (idxX a).succ (idxX b).succ (idxY s).succ (idxY u).succ * e a * e b * y s * y u := by
          simp only [f4_22_of, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring
        rw [hex, p1, p2, p3]; ring
      have hnx : ∑ a : Fin 24, (x + t • e) a * (x + t • e) a = nx + 2 * t * x i + t ^ 2 := by
        have h1 : ∑ a, x a * e a = x i := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
        have h2 : ∑ a, e a * e a = 1 := by simp [e, Pi.single_apply]
        have hex : ∑ a, (x a + t * e a) * (x a + t * e a) = nx + 2 * t * (∑ a, x a * e a) + t ^ 2 * ∑ a, e a * e a := by
          simp only [nx, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, h1, h2] using by ring
      have hAx : ∀ a : Fin 24, ∑ s, y s * ∑ b, A s a b * (x + t • e) b = (∑ s, y s * ∑ b, A s a b * x b) + t * Ay a i := by
        intro a; rw [hAyx_eq]
        have hsing : ∑ b, Ay a b * (t * e b) = t * Ay a i := by
          rw [Finset.sum_eq_single i (fun b _ hb => by simp [e, Pi.single_eq_of_ne hb]) (by simp)]; simp [e]; ring
        have hex : ∑ b, Ay a b * (x b + t * e b) = (∑ b, Ay a b * x b) + ∑ b, Ay a b * (t * e b) := by
          simp only [mul_add, Finset.sum_add_distrib]
        rw [← hAyx_eq x a] at hex; simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hsing]
      have hAx2 : ∑ a : Fin 24, (∑ s, y s * ∑ b, A s a b * (x + t • e) b) ^ 2 =
          (∑ a, (∑ s, y s * ∑ b, A s a b * x b) ^ 2) + 2 * t * (∑ j, (Ay * Ay) i j * x j) + t ^ 2 * ∑ a, Ay a i ^ 2 := by
        simp_rw [hAx]
        have hmid : ∑ a, (∑ s, y s * ∑ b, A s a b * x b) * Ay a i = ∑ j, (Ay * Ay) i j * x j := by
          simp_rw [hAyx_eq]; simp only [Finset.sum_mul, Matrix.mul_apply]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          have hai : Ay i a = Ay a i := congrFun (congrFun hAyT a) i; rw [hai]; ring
        have hex : ∑ a, ((∑ s, y s * ∑ b, A s a b * x b) + t * Ay a i) ^ 2 =
            (∑ a, (∑ s, y s * ∑ b, A s a b * x b) ^ 2) + 2 * t * (∑ a, (∑ s, y s * ∑ b, A s a b * x b) * Ay a i) +
            t ^ 2 * ∑ a, Ay a i ^ 2 := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [hex, hmid]
      rw [hL, hnx, hAx2] at h; dsimp only [cx1, ny] at *; linarith
    linarith [(poly2_zero hpoly).2.1]
  -- 3. cx2
  have hcx2 : ∀ i : Fin 24, 12 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ s : Fin 7,
      T (idxX i).succ (idxX j).succ (idxX k).succ (idxY s).succ * x j * x k * y s = cx2 i := by
    intro i; simp only [cx2, gqform, hQ, Finset.mul_sum]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [symm_ad t1 t2 t3 (idxY s).succ (idxX i).succ (idxX j).succ (idxX k).succ,
      t2 (idxX k).succ (idxX i).succ (idxX j).succ (idxY s).succ,
      t1 (idxX k).succ (idxX j).succ (idxX i).succ (idxY s).succ,
      t2 (idxX j).succ (idxX k).succ (idxX i).succ (idxY s).succ,
      t1 (idxX j).succ (idxX i).succ (idxX k).succ (idxY s).succ]; ring
  -- 4. cx3
  have hcx3 : ∀ i : Fin 24, 4 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24,
      T (idxX i).succ (idxX j).succ (idxX k).succ (idxX l).succ * x j * x k * x l = cx3 i := by
    intro i; set e : Fin 24 → ℝ := Pi.single i 1
    set Sx : Fin 24 → Fin 24 → Fin 24 → Fin 24 → ℝ := fun a b c d =>
      T (idxX a).succ (idxX b).succ (idxX c).succ (idxX d).succ
    have hpoly : ∀ t : ℝ,
        (f4_40_of T x - (nx ^ 2 - 2 * ∑ s, pform A s x ^ 2)) +
        (4 * qgrad Sx x i - cx3 i) * t +
        (6 * (∑ a, ∑ b, ∑ c, ∑ d, Sx a b c d * e a * e b * x c * x d) -
          (2 * nx + 4 * x i ^ 2 - 2 * ∑ s, (4 * (∑ j, A s i j * x j) ^ 2 + 2 * pform A s x * A s i i))) * t ^ 2 +
        (4 * (∑ a, ∑ b, ∑ c, ∑ d, Sx a b c d * e a * e b * e c * x d) -
          (4 * x i - 2 * ∑ s, 4 * (∑ j, A s i j * x j) * A s i i)) * t ^ 3 +
        (quartic Sx e - (1 - 2 * ∑ s, A s i i ^ 2)) * t ^ 4 = 0 := by
      intro t; have h := hf4_40 (x + t • e)
      have h4 := symm4_add_smul (S := Sx) (fun _ _ _ _ => t1 _ _ _ _) (fun _ _ _ _ => t2 _ _ _ _)
        (fun _ _ _ _ => t3 _ _ _ _) x e t
      have hsing : ∑ a : Fin 24, qgrad Sx x a * e a = qgrad Sx x i := by
        rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
      have hnx : ∑ a : Fin 24, (x + t • e) a * (x + t • e) a = nx + 2 * t * x i + t ^ 2 := by
        have h1 : ∑ a, x a * e a = x i := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
        have h2 : ∑ a, e a * e a = 1 := by simp [e, Pi.single_apply]
        have hex : ∑ a, (x a + t * e a) * (x a + t * e a) = nx + 2 * t * (∑ a, x a * e a) + t ^ 2 * ∑ a, e a * e a := by
          simp only [nx, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, h1, h2] using by ring
      have hp_exp : ∀ s : Fin 7, pform A s (x + t • e) =
          pform A s x + 2 * t * (∑ j, A s i j * x j) + t ^ 2 * A s i i := by
        intro s; simp only [pform, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have e1 : ∑ a, ∑ b, A s a b * e a * x b = ∑ b, A s i b * x b := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
        have e2 : ∑ a, ∑ b, A s a b * x a * e b = ∑ b, A s i b * x b := by
          rw [Finset.sum_comm, Finset.sum_eq_single i (fun b _ hb => by simp [e, Pi.single_eq_of_ne hb]) (by simp)]
          refine Finset.sum_congr rfl fun a _ => by
            have hji : A s a i = A s i a := congrFun (congrFun (hAT s) i) a; simp [e, hji]
        have e3 : ∑ a, ∑ b, A s a b * e a * e b = A s i i := by
          rw [Finset.sum_eq_single i (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
          rw [Finset.sum_eq_single i (fun b _ hb => by simp [e, Pi.single_eq_of_ne hb]) (by simp)]; simp [e]
        have hex : ∑ a, ∑ b, A s a b * (x a + t * e a) * (x b + t * e b) =
            (∑ a, ∑ b, A s a b * x a * x b) + t * ((∑ a, ∑ b, A s a b * e a * x b) +
              (∑ a, ∑ b, A s a b * x a * e b)) + t ^ 2 * ∑ a, ∑ b, A s a b * e a * e b := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hex, e1, e2, e3]; ring
      have hp2 : ∑ s : Fin 7, pform A s (x + t • e) ^ 2 =
          (∑ s, pform A s x ^ 2) +
          4 * t * (∑ s, pform A s x * ∑ j, A s i j * x j) +
          t ^ 2 * (∑ s, (4 * (∑ j, A s i j * x j) ^ 2 + 2 * pform A s x * A s i i)) +
          t ^ 3 * (∑ s, 4 * (∑ j, A s i j * x j) * A s i i) +
          t ^ 4 * (∑ s, A s i i ^ 2) := by
        have hstep : ∀ s : Fin 7, pform A s (x + t • e) ^ 2 =
            pform A s x ^ 2 +
            4 * t * (pform A s x * ∑ j, A s i j * x j) +
            t ^ 2 * (4 * (∑ j, A s i j * x j) ^ 2 + 2 * pform A s x * A s i i) +
            t ^ 3 * (4 * (∑ j, A s i j * x j) * A s i i) +
            t ^ 4 * (A s i i ^ 2) := fun s => by rw [hp_exp s]; ring
        rw [Finset.sum_congr rfl fun s _ => hstep s]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      change quartic Sx (x + t • e) = _ at h
      rw [h4, hsing, hnx, hp2] at h
      rw [show f4_40_of T x = quartic Sx x from rfl]; dsimp only [cx3]; ring_nf at h ⊢; linarith
    change 4 * qgrad Sx x i = cx3 i; linarith [(poly4_zero hpoly).2.1]
  -- 5. cy0
  have hcy0 : ∀ s : Fin 7, 4 * ∑ u : Fin 7, ∑ w : Fin 7, ∑ z : Fin 7,
      T (idxY s).succ (idxY u).succ (idxY w).succ (idxY z).succ * y u * y w * y z = cy0 s := by
    intro s; set e : Fin 7 → ℝ := Pi.single s 1
    set Sy : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ := fun a b c d =>
      T (idxY a).succ (idxY b).succ (idxY c).succ (idxY d).succ
    have hpoly : ∀ t : ℝ,
        (f4_04_of T y - ny ^ 2) + (4 * qgrad Sy y s - cy0 s) * t +
        (6 * (∑ a, ∑ b, ∑ c, ∑ d, Sy a b c d * e a * e b * y c * y d) - (2 * ny + 4 * y s ^ 2)) * t ^ 2 +
        (4 * (∑ a, ∑ b, ∑ c, ∑ d, Sy a b c d * e a * e b * e c * y d) - 4 * y s) * t ^ 3 +
        (quartic Sy e - 1) * t ^ 4 = 0 := by
      intro t; have h := hf4_04 (y + t • e)
      have hny : ∑ u : Fin 7, (y + t • e) u * (y + t • e) u = ny + 2 * t * y s + t ^ 2 := by
        have e1 : ∑ u, y u * e u = y s := by
          rw [Finset.sum_eq_single s (fun u _ hu => by simp [e, Pi.single_eq_of_ne hu]) (by simp)]; simp [e]
        have e2 : ∑ u, e u * e u = 1 := by simp [e, Pi.single_apply]
        have hex : ∑ u, (y u + t * e u) * (y u + t * e u) = ny + 2 * t * (∑ u, y u * e u) + t ^ 2 * ∑ u, e u * e u := by
          simp only [ny, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, e1, e2] using by ring
      have h4 := symm4_add_smul (S := Sy) (fun _ _ _ _ => t1 _ _ _ _) (fun _ _ _ _ => t2 _ _ _ _)
        (fun _ _ _ _ => t3 _ _ _ _) y e t
      have hsing : ∑ a : Fin 7, qgrad Sy y a * e a = qgrad Sy y s := by
        rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
      change quartic Sy (y + t • e) = _ at h
      rw [h4, hsing, hny] at h
      rw [show f4_04_of T y = quartic Sy y from rfl]; dsimp only [cy0]; ring_nf at h ⊢; linarith
    change 4 * qgrad Sy y s = cy0 s; linarith [(poly4_zero hpoly).2.1]
  -- 6. cy1 = 0
  have hcy1 : ∀ s : Fin 7, 12 * ∑ j : Fin 24, ∑ u : Fin 7, ∑ w : Fin 7,
      T (idxY s).succ (idxX j).succ (idxY u).succ (idxY w).succ * x j * y u * y w = 0 := by
    intro s; set e : Fin 7 → ℝ := Pi.single s 1
    set S13 : Fin 7 → Fin 7 → Fin 7 → ℝ := fun a b c =>
      ∑ i : Fin 24, T (idxX i).succ (idxY a).succ (idxY b).succ (idxY c).succ * x i
    have hpoly : ∀ t : ℝ,
        (4 * ∑ a, ∑ b, ∑ c, S13 a b c * y a * y b * y c) +
        (12 * ∑ a, ∑ b, ∑ c, S13 a b c * e a * y b * y c) * t +
        (12 * ∑ a, ∑ b, ∑ c, S13 a b c * e a * e b * y c) * t ^ 2 +
        (4 * ∑ a, ∑ b, ∑ c, S13 a b c * e a * e b * e c) * t ^ 3 = 0 := by
      intro t; have h := hf4_13 x (y + t • e)
      have hrew : f4_13_of T x (y + t • e) = 4 * ∑ a, ∑ b, ∑ c, S13 a b c * (y + t • e) a * (y + t • e) b * (y + t • e) c := by
        simp only [f4_13_of, S13, Finset.sum_mul]
        conv_lhs => arg 2; arg 2; ext i; rw [Finset.sum_comm]
        conv_lhs => arg 2; rw [Finset.sum_comm]
        conv_lhs => arg 2; arg 2; ext u; arg 2; ext i; rw [Finset.sum_comm]
        conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
        conv_lhs => arg 2; arg 2; ext u; arg 2; ext w; rw [Finset.sum_comm]
        refine congrArg (4 * ·) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ =>
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_)
        rw [t2 (idxX i).succ (idxY z).succ (idxY u).succ (idxY w).succ,
          t3 (idxX i).succ (idxY u).succ (idxY z).succ (idxY w).succ]; ring
      rw [hrew, symm3_add_smul (S := S13)
        (fun a b c => Finset.sum_congr rfl fun i _ => by rw [t2])
        (fun a b c => Finset.sum_congr rfl fun i _ => by rw [t3])] at h
      linarith
    have hc1 := (poly3_zero hpoly).2.1
    have hsing : 12 * ∑ a, ∑ b, ∑ c, S13 a b c * e a * y b * y c =
        12 * ∑ j : Fin 24, ∑ u : Fin 7, ∑ w : Fin 7,
          T (idxY s).succ (idxX j).succ (idxY u).succ (idxY w).succ * x j * y u * y w := by
      rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
      simp only [e, Pi.single_eq_same, S13, Finset.sum_mul]
      conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      refine congrArg (12 * ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ =>
        Finset.sum_congr rfl fun w _ => ?_); rw [t1]; ring
    linarith
  -- 7. cy2
  have hcy2 : ∀ s : Fin 7, 12 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ u : Fin 7,
      T (idxY s).succ (idxX j).succ (idxX k).succ (idxY u).succ * x j * x k * y u = cy2 s := by
    intro s; set e : Fin 7 → ℝ := Pi.single s 1
    have hpoly : ∀ t : ℝ,
        (f4_22_of T x y - (-6 * nx * ny + 8 * ∑ i, (∑ a, y a * ∑ j, A a i j * x j) ^ 2)) +
        ((12 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ u : Fin 7,
            T (idxY s).succ (idxX j).succ (idxX k).succ (idxY u).succ * x j * x k * y u) - cy2 s) * t +
        ((6 * ∑ j : Fin 24, ∑ k : Fin 24, T (idxX j).succ (idxX k).succ (idxY s).succ (idxY s).succ * x j * x k) -
          (-6 * nx + 8 * ∑ i, (∑ j, A s i j * x j) ^ 2)) * t ^ 2 = 0 := by
      intro t; have h := hf4_22 x (y + t • e)
      have hL : f4_22_of T x (y + t • e) = f4_22_of T x y +
          t * (12 * ∑ j, ∑ k, ∑ u, T (idxY s).succ (idxX j).succ (idxX k).succ (idxY u).succ * x j * x k * y u) +
          t ^ 2 * (6 * ∑ j, ∑ k, T (idxX j).succ (idxX k).succ (idxY s).succ (idxY s).succ * x j * x k) := by
        have p1 : ∑ j, ∑ k, ∑ a, ∑ b, T (idxX j).succ (idxX k).succ (idxY a).succ (idxY b).succ *
            x j * x k * e a * y b = ∑ j, ∑ k, ∑ u, T (idxY s).succ (idxX j).succ (idxX k).succ (idxY u).succ * x j * x k * y u := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
          refine Finset.sum_congr rfl fun u _ => ?_; simp only [e, Pi.single_eq_same]
          rw [t2 (idxX j).succ (idxX k).succ (idxY s).succ (idxY u).succ,
            t1 (idxX j).succ (idxY s).succ (idxX k).succ (idxY u).succ]; ring
        have p2 : ∑ j, ∑ k, ∑ a, ∑ b, T (idxX j).succ (idxX k).succ (idxY a).succ (idxY b).succ *
            x j * x k * y a * e b = ∑ j, ∑ k, ∑ u, T (idxY s).succ (idxX j).succ (idxX k).succ (idxY u).succ * x j * x k * y u := by
          rw [← p1]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; rw [t3]; ring
        have p3 : ∑ j, ∑ k, ∑ a, ∑ b, T (idxX j).succ (idxX k).succ (idxY a).succ (idxY b).succ *
            x j * x k * e a * e b = ∑ j, ∑ k, T (idxX j).succ (idxX k).succ (idxY s).succ (idxY s).succ * x j * x k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
          rw [Finset.sum_eq_single s (fun b _ hb => by simp [e, Pi.single_eq_of_ne hb]) (by simp)]; simp [e]
        have hex : f4_22_of T x (y + t • e) = f4_22_of T x y +
            6 * t * ((∑ j, ∑ k, ∑ a, ∑ b, T (idxX j).succ (idxX k).succ (idxY a).succ (idxY b).succ * x j * x k * e a * y b) +
              (∑ j, ∑ k, ∑ a, ∑ b, T (idxX j).succ (idxX k).succ (idxY a).succ (idxY b).succ * x j * x k * y a * e b)) +
            6 * t ^ 2 * ∑ j, ∑ k, ∑ a, ∑ b, T (idxX j).succ (idxX k).succ (idxY a).succ (idxY b).succ * x j * x k * e a * e b := by
          simp only [f4_22_of, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hex, p1, p2, p3]; ring
      have hny : ∑ a : Fin 7, (y + t • e) a * (y + t • e) a = ny + 2 * t * y s + t ^ 2 := by
        have e1 : ∑ a, y a * e a = y s := by
          rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
        have e2 : ∑ a, e a * e a = 1 := by simp [e, Pi.single_apply]
        have hex : ∑ a, (y a + t * e a) * (y a + t * e a) = ny + 2 * t * (∑ a, y a * e a) + t ^ 2 * ∑ a, e a * e a := by
          simp only [ny, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, e1, e2] using by ring
      have hAx : ∀ i : Fin 24, ∑ a : Fin 7, (y + t • e) a * ∑ j, A a i j * x j =
          (∑ a, y a * ∑ j, A a i j * x j) + t * (∑ j, A s i j * x j) := by
        intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
        congr 1; rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
      have hAx2 : ∑ i : Fin 24, (∑ a : Fin 7, (y + t • e) a * ∑ j, A a i j * x j) ^ 2 =
          (∑ i, (∑ a, y a * ∑ j, A a i j * x j) ^ 2) +
          2 * t * (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) +
          t ^ 2 * ∑ i, (∑ j, A s i j * x j) ^ 2 := by
        have hstep : ∀ i : Fin 24, (∑ a : Fin 7, (y + t • e) a * ∑ j, A a i j * x j) ^ 2 =
            (∑ a, y a * ∑ j, A a i j * x j) ^ 2 +
            2 * t * ((∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) +
            t ^ 2 * (∑ j, A s i j * x j) ^ 2 := fun i => by rw [hAx i, hAyx_eq x i]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hL, hny, hAx2] at h; dsimp only [cy2, nx] at *; linarith
    linarith [(poly2_zero hpoly).2.1]
  -- 8. cy3
  have hcy3 : ∀ s : Fin 7, 4 * ∑ j : Fin 24, ∑ k : Fin 24, ∑ l : Fin 24,
      T (idxY s).succ (idxX j).succ (idxX k).succ (idxX l).succ * x j * x k * x l = cy3 s := by
    intro s; simp only [cy3, qform, hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  refine ⟨fun r i => ?_, fun r s => ?_⟩
  · rw [hgf4_scale r (idxX i), hcx0 i, hcx1 i, hcx2 i, hcx3 i, zero_add]
  · rw [hgf4_scale r (idxY s), hcy0 s, hcy1 s, hcy2 s, hcy3 s]; ring

private lemma ot_tr_Ay2 {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    {A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ}
    (t1 : ∀ a b c d, T a b c d = T b a c d) (t2 : ∀ a b c d, T a b c d = T a c b d)
    (t3 : ∀ a b c d, T a b c d = T a b d c)
    (hAT : ∀ s, (A s).transpose = A s)
    (hL : ∀ z : Fin 32 → ℝ, ∑ a, ∑ c, ∑ d, T a a c d * z c * z d = 2 * ∑ a, z a * z a)
    (h00ij : ∀ i j : Fin 31, 6 * T 0 0 i.succ j.succ = if i = j then Bdiag i else 0)
    (hf4_22 : ∀ x y, f4_22_of T x y = -6 * (∑ i, x i * x i) * (∑ s, y s * y s) +
      8 * ∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2)
    (hf4_04 : ∀ y, f4_04_of T y = (∑ s, y s * y s) ^ 2)
    (y : Fin 7 → ℝ) :
    (Ay_of A y * Ay_of A y).trace = 18 * ∑ s, y s * y s := by
  set Ay := Ay_of A y; set ny := ∑ s, y s * y s
  have hAyT : Ay.transpose = Ay := by
    simp only [Ay, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hAy_apply : ∀ i j, Ay i j = ∑ s, y s * A s i j := fun i j => by
    simp [Ay, Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hz := hL (pack2 0 (packXY 0 y))
  have hnorm : ∑ a : Fin 32, pack2 0 (packXY 0 y) a * pack2 0 (packXY 0 y) a = ny := by
    rw [sum_fin32_cons]; simp [pack2, sum_fin31_split, packXY_idxX, packXY_idxY, ny]
  have hlhs_y : ∀ a : Fin 32, ∑ c, ∑ d, T a a c d * pack2 0 (packXY 0 y) c * pack2 0 (packXY 0 y) d =
      ∑ r : Fin 7, ∑ u : Fin 7, T a a (idxY r).succ (idxY u).succ * y r * y u := by
    intro a; simp [sum_fin32_cons, pack2, sum_fin31_split, packXY_idxX, packXY_idxY]
  simp_rw [hlhs_y] at hz; rw [hnorm, sum_fin32_cons, sum_fin31_split] at hz
  have h0 : ∑ r : Fin 7, ∑ u : Fin 7, T 0 0 (idxY r).succ (idxY u).succ * y r * y u = -ny := by
    have hper : ∀ r u : Fin 7, T 0 0 (idxY r).succ (idxY u).succ = if r = u then -1 else 0 := by
      intro r u; have h := h00ij (idxY r) (idxY u)
      have hidx : (idxY r = idxY u) ↔ (r = u) :=
        ⟨fun h => by ext; have := congrArg Fin.val h; simp [idxY] at this; omega, fun h => by subst h; rfl⟩
      have hbd : Bdiag (idxY r) = -6 := by dsimp [Bdiag, idxY]; rw [if_neg (by omega)]
      simp only [hidx, hbd] at h
      by_cases hru : r = u <;> simp [hru] at h ⊢ <;> linarith
    simp_rw [hper]; simp only [ny, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r (fun u _ hu => by simp [Ne.symm hu]) (by simp)]; simp
  have hX : ∑ i : Fin 24, ∑ r : Fin 7, ∑ u : Fin 7,
      T (idxX i).succ (idxX i).succ (idxY r).succ (idxY u).succ * y r * y u =
      -24 * ny + (4 / 3 : ℝ) * (Ay * Ay).trace := by
    have hper : ∀ i : Fin 24, ∑ r : Fin 7, ∑ u : Fin 7,
        T (idxX i).succ (idxX i).succ (idxY r).succ (idxY u).succ * y r * y u =
        -ny + (4 / 3 : ℝ) * ∑ a : Fin 24, Ay a i ^ 2 := by
      intro i; have h := hf4_22 (Pi.single i 1) y
      simp only [f4_22_of] at h
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)] at h
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at h
      simp only [Pi.single_eq_same, mul_one] at h
      have he1 : ∑ a : Fin 24, (Pi.single i (1 : ℝ) : Fin 24 → ℝ) a * (Pi.single i (1 : ℝ) : Fin 24 → ℝ) a = 1 := by
        simp [Pi.single_apply]
      have hAe : ∀ a : Fin 24, ∑ s : Fin 7, y s * ∑ j : Fin 24, A s a j * (Pi.single i (1 : ℝ) : Fin 24 → ℝ) j = Ay a i := by
        intro a; rw [hAy_apply]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
      rw [he1] at h; simp_rw [hAe] at h; dsimp only [ny] at *; linarith
    simp_rw [hper, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have htr : ∑ i : Fin 24, ∑ a : Fin 24, Ay a i ^ 2 = (Ay * Ay).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      have hia : Ay i a = Ay a i := congrFun (congrFun hAyT a) i; rw [hia, sq]
    rw [htr]; ring
  have hY : ∑ s : Fin 7, ∑ r : Fin 7, ∑ u : Fin 7,
      T (idxY s).succ (idxY s).succ (idxY r).succ (idxY u).succ * y r * y u = 3 * ny := by
    have hper : ∀ s : Fin 7, 6 * ∑ r : Fin 7, ∑ u : Fin 7,
        T (idxY s).succ (idxY s).succ (idxY r).succ (idxY u).succ * y r * y u = 2 * ny + 4 * y s ^ 2 := by
      intro s; set e : Fin 7 → ℝ := Pi.single s 1
      set Sy : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ := fun a b c d =>
        T (idxY a).succ (idxY b).succ (idxY c).succ (idxY d).succ
      have hpoly : ∀ t : ℝ,
          (quartic Sy y - ny ^ 2) +
          (4 * qgrad Sy y s - 4 * ny * y s) * t +
          (6 * (∑ a, ∑ b, ∑ c, ∑ d, Sy a b c d * e a * e b * y c * y d) - (2 * ny + 4 * y s ^ 2)) * t ^ 2 +
          (4 * (∑ a, ∑ b, ∑ c, ∑ d, Sy a b c d * e a * e b * e c * y d) - 4 * y s) * t ^ 3 +
          (quartic Sy e - 1) * t ^ 4 = 0 := by
        intro t; have h := hf4_04 (y + t • e)
        have hny : ∑ u : Fin 7, (y + t • e) u * (y + t • e) u = ny + 2 * t * y s + t ^ 2 := by
          have e1 : ∑ u, y u * e u = y s := by
            rw [Finset.sum_eq_single s (fun u _ hu => by simp [e, Pi.single_eq_of_ne hu]) (by simp)]; simp [e]
          have e2 : ∑ u, e u * e u = 1 := by simp [e, Pi.single_apply]
          have hex : ∑ u, (y u + t * e u) * (y u + t * e u) = ny + 2 * t * (∑ u, y u * e u) + t ^ 2 * ∑ u, e u * e u := by
            simp only [ny, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, e1, e2] using by ring
        have h4 := symm4_add_smul (S := Sy) (fun _ _ _ _ => t1 _ _ _ _) (fun _ _ _ _ => t2 _ _ _ _)
          (fun _ _ _ _ => t3 _ _ _ _) y e t
        have hsing : ∑ a : Fin 7, qgrad Sy y a * e a = qgrad Sy y s := by
          rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]; simp [e]
        change quartic Sy (y + t • e) = _ at h
        rw [h4, hsing, hny] at h; ring_nf at h ⊢; linarith
      have hc2 := (poly4_zero hpoly).2.2.1
      have hsing2 : ∑ a, ∑ b, ∑ c, ∑ d, Sy a b c d * e a * e b * y c * y d =
          ∑ r : Fin 7, ∑ u : Fin 7, T (idxY s).succ (idxY s).succ (idxY r).succ (idxY u).succ * y r * y u := by
        rw [Finset.sum_eq_single s (fun a _ ha => by simp [e, Pi.single_eq_of_ne ha]) (by simp)]
        rw [Finset.sum_eq_single s (fun b _ hb => by simp [e, Pi.single_eq_of_ne hb]) (by simp)]; simp [e, Sy]
      rw [hsing2] at hc2; linarith
    have h6 : 6 * ∑ s : Fin 7, ∑ r : Fin 7, ∑ u : Fin 7,
        T (idxY s).succ (idxY s).succ (idxY r).succ (idxY u).succ * y r * y u = 18 * ny := by
      rw [Finset.mul_sum]; simp_rw [hper, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hsq : ∑ s : Fin 7, y s ^ 2 = ny := Finset.sum_congr rfl fun s _ => sq (y s)
      rw [hsq]; ring
    linarith
  rw [h0, hX, hY] at hz; linarith

private lemma ot_from_PDE1_PDE0 {T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ}
    {A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ}
    {Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ}
    (hAT : ∀ s, (A s).transpose = A s)
    (hPDE1 : ∀ v, 2 * f2_of v * f3_of T v + ∑ i : Fin 31, gf3_of T v i * gf4_of T v i = 0)
    (hPDE0 : ∀ v, f3_of T v ^ 2 + ∑ i : Fin 31, gf4_of T v i ^ 2 = 16 * (∑ i, v i * v i) ^ 3)
    (hf3_eq : ∀ x y, f3_of T (packXY x y) = 8 * ∑ s : Fin 7, y s * pform A s x)
    (hgf3_x : ∀ x y i, gf3_of T (packXY x y) (idxX i) = 16 * ∑ s : Fin 7, y s * ∑ j, A s i j * x j)
    (hgf3_y : ∀ x y s, gf3_of T (packXY x y) (idxY s) = 8 * pform A s x)
    (hgf4 : ∀ x y,
      let Ay := Ay_of A y
      let nx := ∑ i, x i * x i
      let ny := ∑ s, y s * y s
      (∀ (r : ℝ) (i : Fin 24), gf4_of T (packXY (r • x) y) (idxX i) =
        r * (-12 * ny * x i + 16 * ∑ j, (Ay * Ay) i j * x j) +
        r ^ 2 * (8 * ∑ a, y a * gqform Q a x i) +
        r ^ 3 * (4 * nx * x i - 8 * ∑ s, pform A s x * ∑ j, A s i j * x j)) ∧
      (∀ (r : ℝ) (s : Fin 7), gf4_of T (packXY (r • x) y) (idxY s) =
        (4 * ny * y s) +
        r ^ 2 * (-12 * nx * y s + 16 * ∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) +
        r ^ 3 * (8 * qform Q s x)))
    (y : Fin 7 → ℝ) :
    (Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y) ∧
    (∀ x : Fin 24 → ℝ, ∑ i, (∑ j, Ay_of A y i j * x j) * (∑ a, y a * gqform Q a x i) = 0) ∧
    (∀ x : Fin 24 → ℝ, ∑ i, (∑ j, (Ay_of A y * Ay_of A y) i j * x j) * (∑ a, y a * gqform Q a x i) =
      2 * (∑ s, y s * y s) * ∑ a, y a * qform Q a x) ∧
    (∀ x : Fin 24 → ℝ,
      (∑ s, y s * pform A s x) ^ 2 +
      (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
      3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay_of A y * Ay_of A y) i j * x j)) -
      4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay_of A y i j * x j) ^ 2) +
      4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay_of A y i j * x j)) ^ 2) = 0) := by
  set Ay := Ay_of A y; set ny := ∑ s, y s * y s
  have hAyT : Ay.transpose = Ay := by
    simp only [Ay, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hAy_apply : ∀ i j, Ay i j = ∑ s, y s * A s i j := fun i j => by
    simp [Ay, Ay_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hAyx_eq : ∀ (x : Fin 24 → ℝ) (i : Fin 24), ∑ s, y s * ∑ j, A s i j * x j = ∑ j, Ay i j * x j := by
    intro x i; simp_rw [hAy_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
  have hpy_Ay : ∀ x : Fin 24 → ℝ, ∑ s, y s * pform A s x = ∑ i, ∑ j, Ay i j * x i * x j := by
    intro x; simp only [pform, hAy_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hper_x : ∀ x : Fin 24 → ℝ,
      (∑ i, ∑ j, (Ay * Ay * Ay) i j * x i * x j = ny * ∑ i, ∑ j, Ay i j * x i * x j) ∧
      (∑ i, (∑ j, Ay i j * x j) * (∑ a, y a * gqform Q a x i) = 0) ∧
      (∑ i, (∑ j, (Ay * Ay) i j * x j) * (∑ a, y a * gqform Q a x i) = 2 * ny * ∑ a, y a * qform Q a x) ∧
      ((∑ s, y s * pform A s x) ^ 2 + (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
        3 * ny * (∑ s, pform A s x ^ 2) -
        4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay * Ay) i j * x j)) -
        4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay i j * x j) ^ 2) +
        4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) ^ 2) = 0) := by
    intro x
    set nx := ∑ i, x i * x i
    set py := ∑ s, y s * pform A s x
    set cx1 : Fin 24 → ℝ := fun i => -12 * ny * x i + 16 * ∑ j, (Ay * Ay) i j * x j
    set cx2 : Fin 24 → ℝ := fun i => 8 * ∑ a, y a * gqform Q a x i
    set cx3 : Fin 24 → ℝ := fun i => 4 * nx * x i - 8 * ∑ s, pform A s x * ∑ j, A s i j * x j
    set cy0 : Fin 7 → ℝ := fun s => 4 * ny * y s
    set cy2 : Fin 7 → ℝ := fun s => -12 * nx * y s + 16 * ∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)
    set cy3 : Fin 7 → ℝ := fun s => 8 * qform Q s x
    obtain ⟨hgf4x, hgf4y⟩ := hgf4 x y
    -- PDE1 polynomial in r
    have hpoly1 : ∀ r : ℝ,
        0 + 0 * r +
        (-96 * ny * py + (∑ i, (16 * ∑ j, Ay i j * x j) * cx1 i) + (∑ s, (8 * pform A s x) * cy0 s)) * r ^ 2 +
        (∑ i, (16 * ∑ j, Ay i j * x j) * cx2 i) * r ^ 3 +
        (32 * nx * py + (∑ i, (16 * ∑ j, Ay i j * x j) * cx3 i) + (∑ s, (8 * pform A s x) * cy2 s)) * r ^ 4 +
        (∑ s, (8 * pform A s x) * cy3 s) * r ^ 5 + 0 * r ^ 6 = 0 := by
      intro r
      have h := hPDE1 (packXY (r • x) y)
      rw [ot_f2_xy, hf3_eq, sum_fin31_split] at h
      simp_rw [hgf3_x, hgf3_y, hgf4x r, hgf4y r] at h
      have hnx : ∑ i : Fin 24, (r • x) i * (r • x) i = r ^ 2 * nx := by
        simp only [nx, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hpy_r : ∑ s : Fin 7, y s * pform A s (r • x) = r ^ 2 * py := by
        simp only [py, pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hgx_r : ∀ i : Fin 24, 16 * ∑ s : Fin 7, y s * ∑ j : Fin 24, A s i j * (r • x) j =
          r * (16 * ∑ j, Ay i j * x j) := by
        intro i; rw [hAyx_eq]; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hgy_r : ∀ s : Fin 7, 8 * pform A s (r • x) = r ^ 2 * (8 * pform A s x) := by
        intro s; simp only [pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hnx, hpy_r, hgx_r, hgy_r] at h
      have hsx : ∑ i : Fin 24, r * (16 * ∑ j, Ay i j * x j) * (r * cx1 i + r ^ 2 * cx2 i + r ^ 3 * cx3 i) =
          (∑ i, (16 * ∑ j, Ay i j * x j) * cx1 i) * r ^ 2 +
          (∑ i, (16 * ∑ j, Ay i j * x j) * cx2 i) * r ^ 3 +
          (∑ i, (16 * ∑ j, Ay i j * x j) * cx3 i) * r ^ 4 := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      have hsy : ∑ s : Fin 7, r ^ 2 * (8 * pform A s x) * (cy0 s + r ^ 2 * cy2 s + r ^ 3 * cy3 s) =
          (∑ s, (8 * pform A s x) * cy0 s) * r ^ 2 +
          (∑ s, (8 * pform A s x) * cy2 s) * r ^ 4 +
          (∑ s, (8 * pform A s x) * cy3 s) * r ^ 5 := by
        simp only [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      change _ + ((∑ i, r * (16 * ∑ j, Ay i j * x j) * (r * cx1 i + r ^ 2 * cx2 i + r ^ 3 * cx3 i)) +
        (∑ s, r ^ 2 * (8 * pform A s x) * (cy0 s + r ^ 2 * cy2 s + r ^ 3 * cy3 s))) = 0 at h
      rw [hsx, hsy] at h; dsimp only [ny] at *; linarith
    obtain ⟨_, _, h1_c2, h1_c3, _, _, _⟩ := poly6_zero hpoly1
    -- From h1_c2: Ay^3 quad
    have hpy_eq : py = ∑ i, ∑ j, Ay i j * x i * x j := hpy_Ay x
    have hAy3_q : ∑ i, ∑ j, (Ay * Ay * Ay) i j * x i * x j = ny * ∑ i, ∑ j, Ay i j * x i * x j := by
      have ht1 : ∑ s : Fin 7, (8 * pform A s x) * cy0 s = 32 * ny * py := by
        simp only [cy0, py, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      have ht2 : ∑ i : Fin 24, (16 * ∑ j, Ay i j * x j) * cx1 i =
          -192 * ny * py + 256 * ∑ i, ∑ j, (Ay * Ay * Ay) i j * x i * x j := by
        simp only [cx1, mul_add, Finset.sum_add_distrib]
        have s1 : ∑ i : Fin 24, (16 * ∑ j, Ay i j * x j) * (-12 * ny * x i) = -192 * ny * py := by
          rw [hpy_eq]; simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have s2 : ∑ i : Fin 24, (16 * ∑ j, Ay i j * x j) * (16 * ∑ k, (Ay * Ay) i k * x k) =
            256 * ∑ j, ∑ k, (Ay * Ay * Ay) j k * x j * x k := by
          have hm : ∀ i, (16 * ∑ j, Ay i j * x j) * (16 * ∑ k, (Ay * Ay) i k * x k) =
              256 * ∑ j, ∑ k, (Ay j i * (Ay * Ay) i k) * x j * x k := by
            intro i; rw [show 16 * (∑ j, Ay i j * x j) * (16 * ∑ k, (Ay * Ay) i k * x k) =
                256 * ((∑ j, Ay i j * x j) * ∑ k, (Ay * Ay) i k * x k) by ring]
            congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            have hji : Ay j i = Ay i j := congrFun (congrFun hAyT i) j; rw [hji]; ring
          simp_rw [hm, ← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          conv_rhs => rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
        rw [s1, s2]
      rw [ht1, ht2, hpy_eq] at h1_c2; linarith
    -- From h1_c3: OT-2
    have hOT2_x : ∑ i, (∑ j, Ay i j * x j) * (∑ a, y a * gqform Q a x i) = 0 := by
      have : ∑ i : Fin 24, (16 * ∑ j, Ay i j * x j) * cx2 i =
          128 * ∑ i, (∑ j, Ay i j * x j) * (∑ a, y a * gqform Q a x i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [cx2]; ring
      linarith
    -- PDE0 polynomial in r
    have hpoly0 : ∀ r : ℝ,
        ((∑ s, cy0 s ^ 2) - 16 * ny ^ 3) +
        0 * r +
        ((∑ i, cx1 i ^ 2) + 2 * (∑ s, cy0 s * cy2 s) - 48 * nx * ny ^ 2) * r ^ 2 +
        (2 * (∑ i, cx1 i * cx2 i) + 2 * (∑ s, cy0 s * cy3 s)) * r ^ 3 +
        (64 * py ^ 2 + (∑ i, cx2 i ^ 2) + 2 * (∑ i, cx1 i * cx3 i) + (∑ s, cy2 s ^ 2) - 48 * nx ^ 2 * ny) * r ^ 4 +
        (2 * (∑ i, cx2 i * cx3 i) + 2 * (∑ s, cy2 s * cy3 s)) * r ^ 5 +
        ((∑ i, cx3 i ^ 2) + (∑ s, cy3 s ^ 2) - 16 * nx ^ 3) * r ^ 6 = 0 := by
      intro r
      have h := hPDE0 (packXY (r • x) y)
      rw [hf3_eq, sum_fin31_split, sum_fin31_split] at h
      simp_rw [packXY_idxX, packXY_idxY, hgf4x r, hgf4y r] at h
      have hnx : ∑ i : Fin 24, (r • x) i * (r • x) i = r ^ 2 * nx := by
        simp only [nx, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hpy_r : ∑ s : Fin 7, y s * pform A s (r • x) = r ^ 2 * py := by
        simp only [py, pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hnx, hpy_r] at h
      have hsx : ∑ i : Fin 24, (r * cx1 i + r ^ 2 * cx2 i + r ^ 3 * cx3 i) ^ 2 =
          (∑ i, cx1 i ^ 2) * r ^ 2 + (2 * ∑ i, cx1 i * cx2 i) * r ^ 3 +
          ((∑ i, cx2 i ^ 2) + 2 * ∑ i, cx1 i * cx3 i) * r ^ 4 +
          (2 * ∑ i, cx2 i * cx3 i) * r ^ 5 + (∑ i, cx3 i ^ 2) * r ^ 6 := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsy : ∑ s : Fin 7, (cy0 s + r ^ 2 * cy2 s + r ^ 3 * cy3 s) ^ 2 =
          (∑ s, cy0 s ^ 2) + (2 * ∑ s, cy0 s * cy2 s) * r ^ 2 + (2 * ∑ s, cy0 s * cy3 s) * r ^ 3 +
          (∑ s, cy2 s ^ 2) * r ^ 4 + (2 * ∑ s, cy2 s * cy3 s) * r ^ 5 + (∑ s, cy3 s ^ 2) * r ^ 6 := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      change (8 * (r ^ 2 * py)) ^ 2 + ((∑ i, (r * cx1 i + r ^ 2 * cx2 i + r ^ 3 * cx3 i) ^ 2) +
        (∑ s, (cy0 s + r ^ 2 * cy2 s + r ^ 3 * cy3 s) ^ 2)) = 16 * (r ^ 2 * nx + ny) ^ 3 at h
      rw [hsx, hsy] at h; linarith
    obtain ⟨_, _, _, h0_c3, h0_c4, _, _⟩ := poly6_zero hpoly0
    -- From h0_c3: OT-5
    have hOT5_x : ∑ i, (∑ j, (Ay * Ay) i j * x j) * (∑ a, y a * gqform Q a x i) = 2 * ny * ∑ a, y a * qform Q a x := by
      have heul_q : ∑ i : Fin 24, x i * ∑ a : Fin 7, y a * gqform Q a x i = 3 * ∑ a, y a * qform Q a x := by
        simp only [gqform, qform, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have t1' : 2 * ∑ i, cx1 i * cx2 i =
          -192 * ny * (∑ i, x i * ∑ a, y a * gqform Q a x i) +
          256 * ∑ i, (∑ j, (Ay * Ay) i j * x j) * (∑ a, y a * gqform Q a x i) := by
        have hstep : ∀ i : Fin 24, 2 * (cx1 i * cx2 i) =
            -192 * ny * (x i * ∑ a, y a * gqform Q a x i) +
            256 * ((∑ j, (Ay * Ay) i j * x j) * (∑ a, y a * gqform Q a x i)) := fun i => by
          dsimp only [cx1, cx2]; ring
        rw [Finset.mul_sum]; simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      have t2' : 2 * ∑ s, cy0 s * cy3 s = 64 * ny * ∑ a, y a * qform Q a x := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by dsimp only [cy0, cy3]; ring
      rw [t1', heul_q, t2'] at h0_c3; linarith
    -- From h0_c4: OT-42
    have hOT42_x : py ^ 2 + (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
        3 * ny * (∑ s, pform A s x ^ 2) -
        4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay * Ay) i j * x j)) -
        4 * nx * (∑ i, (∑ j, Ay i j * x j) ^ 2) +
        4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) ^ 2) = 0 := by
      have hsq2 : ∑ i, cx2 i ^ 2 = 64 * ∑ i, (∑ a, y a * gqform Q a x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [cx2]; ring
      have hAy2x_x : ∑ i, (∑ j, (Ay * Ay) i j * x j) * x i = ∑ i, (∑ j, Ay i j * x j) ^ 2 := by
        simp only [sq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hjk : Ay j k = Ay k j := congrFun (congrFun hAyT k) j; rw [hjk]; ring
      have hAsx_x : ∀ s, ∑ i, x i * (∑ j, A s i j * x j) = pform A s x := fun s => by
        simp only [pform, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h13 : 2 * ∑ i, cx1 i * cx3 i =
          -96 * nx ^ 2 * ny + 192 * ny * (∑ s, pform A s x ^ 2) +
          128 * nx * (∑ i, (∑ j, Ay i j * x j) ^ 2) -
          256 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay * Ay) i j * x j)) := by
        have hex : 2 * ∑ i, cx1 i * cx3 i =
            -96 * nx * ny * (∑ i, x i * x i) +
            192 * ny * (∑ i, x i * ∑ s, pform A s x * ∑ j, A s i j * x j) +
            128 * nx * (∑ i, (∑ j, (Ay * Ay) i j * x j) * x i) -
            256 * (∑ i, (∑ j, (Ay * Ay) i j * x j) * ∑ s, pform A s x * ∑ j, A s i j * x j) := by
          have hstep : ∀ i : Fin 24, 2 * (cx1 i * cx3 i) =
              -96 * nx * ny * (x i * x i) +
              192 * ny * (x i * ∑ s, pform A s x * ∑ j, A s i j * x j) +
              128 * nx * ((∑ j, (Ay * Ay) i j * x j) * x i) -
              256 * ((∑ j, (Ay * Ay) i j * x j) * ∑ s, pform A s x * ∑ j, A s i j * x j) := fun i => by
            dsimp only [cx1, cx3]; ring
          rw [Finset.mul_sum]; simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have sA : ∑ i, x i * ∑ s, pform A s x * ∑ j, A s i j * x j = ∑ s, pform A s x ^ 2 := by
          conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [sq, ← hAsx_x s, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have sB : ∑ i, (∑ j, (Ay * Ay) i j * x j) * ∑ s, pform A s x * ∑ j, A s i j * x j =
            ∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay * Ay) i j * x j) := by
          conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hex, sA, hAy2x_x, sB]; dsimp only [nx]; ring
      have hcy2_sq : ∑ s, cy2 s ^ 2 =
          144 * nx ^ 2 * ny - 384 * nx * (∑ i, (∑ j, Ay i j * x j) ^ 2) +
          256 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) ^ 2) := by
        have hcr : ∑ s, y s * ∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j) =
            ∑ i, (∑ j, Ay i j * x j) ^ 2 := by
          conv_lhs => arg 2; ext s; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, ← hAyx_eq x i, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
        have hex : ∑ s, cy2 s ^ 2 =
            144 * nx ^ 2 * (∑ s, y s * y s) -
            384 * nx * (∑ s, y s * ∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) +
            256 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) ^ 2) := by
          have hstep : ∀ s : Fin 7, cy2 s ^ 2 =
              144 * nx ^ 2 * (y s * y s) -
              384 * nx * (y s * ∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) +
              256 * (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay i j * x j)) ^ 2 := fun s => by
            dsimp only [cy2]; ring
          simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hex, hcr]
      rw [hsq2, h13, hcy2_sq] at h0_c4; linarith
    exact ⟨hAy3_q, hOT2_x, hOT5_x, hOT42_x⟩
  refine ⟨symm_mat_eq_of_quad (by rw [Matrix.transpose_mul, Matrix.transpose_mul, hAyT, Matrix.mul_assoc])
      (by rw [Matrix.transpose_smul, hAyT]) fun x => ?_,
    fun x => (hper_x x).2.1, fun x => (hper_x x).2.2.1, fun x => (hper_x x).2.2.2⟩
  have hrhs : ∑ i, ∑ j, (ny • Ay) i j * x i * x j = ny * ∑ i, ∑ j, Ay i j * x i * x j := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]; exact (hper_x x).1

end OTExtraction

section CoreAlgebra

private lemma dot_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.transpose = M)
    (u v : Fin n → ℝ) :
    ∑ i, (M.mulVec u i) * v i = ∑ i, u i * (M.mulVec v i) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : M j i = M i j := congrFun (congrFun hM i) j; rw [hji]; ring

private lemma dot_idemp_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPT : P.transpose = P) (hPsq : P * P = P) (u : Fin n → ℝ) :
    ∑ i, P.mulVec u i * P.mulVec u i = ∑ i, u i * P.mulVec u i := by
  rw [dot_mulVec_symm hPT u (P.mulVec u), Matrix.mulVec_mulVec, hPsq]

private lemma orth7_sum_cols {R : Matrix (Fin 7) (Fin 7) ℝ} (hR : R.transpose * R = 1)
    (f g : Fin 7 → ℝ) :
    ∑ t : Fin 7, (∑ s, R s t * f s) * (∑ s, R s t * g s) = ∑ s, f s * g s := by
  have hR' : R * R.transpose = 1 := mul_eq_one_comm.1 hR
  have hrow : ∀ a b : Fin 7, ∑ t, R a t * R b t = if a = b then 1 else 0 := fun a b => by
    have h := congrFun (congrFun hR' a) b
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have h1 : ∑ t : Fin 7, (∑ s, R s t * f s) * (∑ u, R u t * g u) =
      ∑ s, ∑ u, (∑ t, R s t * R u t) * f s * g u := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [h1]; refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [hrow]; rw [Finset.sum_eq_single s (fun u _ hu => by simp [Ne.symm hu]) (by simp)]; simp

private lemma orth7_norm_tail {R : Matrix (Fin 7) (Fin 7) ℝ} (hR : R.transpose * R = 1)
    (c : Fin 6 → ℝ) :
    ∑ s : Fin 7, (∑ t : Fin 6, c t * R s t.succ) * (∑ t : Fin 6, c t * R s t.succ) =
      ∑ t : Fin 6, c t ^ 2 := by
  have hcol : ∀ r t : Fin 7, ∑ s, R s r * R s t = if r = t then 1 else 0 := fun r t => by
    have h := congrFun (congrFun hR r) t
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  let f : Fin 7 → ℝ := Fin.cons 0 c
  have hzf : ∀ s, ∑ t : Fin 6, c t * R s t.succ = ∑ u : Fin 7, R s u * f u := fun s => by
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [f, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t _ => mul_comm (c t) (R s t.succ)
  simp_rw [hzf]
  have hex : ∑ s, (∑ u, R s u * f u) * (∑ w, R s w * f w) =
      ∑ u, ∑ w, (∑ s, R s u * R s w) * f u * f w := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hex]
  have h2 : ∑ u, ∑ w, (∑ s, R s u * R s w) * f u * f w = ∑ u : Fin 7, f u * f u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [hcol]; rw [Finset.sum_eq_single u (fun w _ hw => by simp [Ne.symm hw]) (by simp)]; simp
  rw [h2, Fin.sum_univ_succ]; simp [f, sq]

-- Spectral projections of A0 with A0^T = A0, A0^3 = A0, tr A0 = 0, tr (A0^2) = 18
private structure SpecProj (A0 : Matrix (Fin 24) (Fin 24) ℝ) where
  Pp : Matrix (Fin 24) (Fin 24) ℝ
  Pm : Matrix (Fin 24) (Fin 24) ℝ
  P0 : Matrix (Fin 24) (Fin 24) ℝ
  hPpT : Pp.transpose = Pp
  hPmT : Pm.transpose = Pm
  hP0T : P0.transpose = P0
  hPp_sq : Pp * Pp = Pp
  hPm_sq : Pm * Pm = Pm
  hP0_sq : P0 * P0 = P0
  hPpm : Pp * Pm = 0
  hPmp : Pm * Pp = 0
  hPp0 : Pp * P0 = 0
  hP0p : P0 * Pp = 0
  hPm0 : Pm * P0 = 0
  hP0m : P0 * Pm = 0
  hPsum : Pp + Pm + P0 = 1
  hA0Pp : A0 * Pp = Pp
  hPpA0 : Pp * A0 = Pp
  hA0Pm : A0 * Pm = -Pm
  hPmA0 : Pm * A0 = -Pm
  hA0P0 : A0 * P0 = 0
  hP0A0 : P0 * A0 = 0
  hA0_eq : A0 = Pp - Pm
  hA02_eq : A0 * A0 = Pp + Pm
  hdimPp : Module.finrank ℝ (LinearMap.range Pp.toLin') = 9
  hdimP0 : Module.finrank ℝ (LinearMap.range P0.toLin') = 6

private noncomputable def mkSpecProj {A0 : Matrix (Fin 24) (Fin 24) ℝ}
    (hA0T : A0.transpose = A0) (hA03 : A0 * A0 * A0 = A0)
    (hA0Tr : A0.trace = 0) (hA02Tr : (A0 * A0).trace = 18) : SpecProj A0 := by
  set Pp : Matrix (Fin 24) (Fin 24) ℝ := (1 / 2 : ℝ) • (A0 * A0 + A0)
  set Pm : Matrix (Fin 24) (Fin 24) ℝ := (1 / 2 : ℝ) • (A0 * A0 - A0)
  set P0 : Matrix (Fin 24) (Fin 24) ℝ := 1 - A0 * A0
  have hA03' : A0 * (A0 * A0) = A0 := by rw [← Matrix.mul_assoc, hA03]
  have hA04 : A0 * A0 * (A0 * A0) = A0 * A0 := by
    calc A0 * A0 * (A0 * A0) = (A0 * A0 * A0) * A0 := by simp only [Matrix.mul_assoc]
      _ = A0 * A0 := by rw [hA03]
  have hPpT : Pp.transpose = Pp := by simp [Pp, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, hA0T]
  have hPmT : Pm.transpose = Pm := by simp [Pm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA0T]
  have hP0T : P0.transpose = P0 := by simp [P0, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hA0T]
  have hPp_sq : Pp * Pp = Pp := by
    simp only [Pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hA04, hA03', hA03, smul_smul]
    ext i j; simp; ring
  have hPm_sq : Pm * Pm = Pm := by
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, hA04, hA03', hA03, smul_smul]
    ext i j; simp; ring
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA04]
    ext i j; simp
  have hPpm : Pp * Pm = 0 := by
    simp only [Pp, Pm, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, hA04, hA03', hA03]
    ext i j; simp; ring
  have hPmp : Pm * Pp = 0 := by
    have := congrArg Matrix.transpose hPpm; simpa [Matrix.transpose_mul, hPpT, hPmT] using this
  have hPp0 : Pp * P0 = 0 := by
    simp only [Pp, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, hA04, hA03', hA03]
    ext i j; simp
  have hP0p : P0 * Pp = 0 := by
    have := congrArg Matrix.transpose hPp0; simpa [Matrix.transpose_mul, hPpT, hP0T] using this
  have hPm0 : Pm * P0 = 0 := by
    simp only [Pm, P0, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hA04, hA03', hA03]
    ext i j; simp
  have hP0m : P0 * Pm = 0 := by
    have := congrArg Matrix.transpose hPm0; simpa [Matrix.transpose_mul, hPmT, hP0T] using this
  have hA0Pp : A0 * Pp = Pp := by
    simp only [Pp, Matrix.mul_smul, Matrix.mul_add, hA03']; ext i j; simp [Pp]; ring
  have hPpA0 : Pp * A0 = Pp := by
    have := congrArg Matrix.transpose hA0Pp; simpa [Matrix.transpose_mul, hPpT, hA0T] using this
  have hA0Pm : A0 * Pm = -Pm := by
    simp only [Pm, Matrix.mul_smul, Matrix.mul_sub, hA03']; ext i j; simp [Pm]; ring
  have hPmA0 : Pm * A0 = -Pm := by
    have := congrArg Matrix.transpose hA0Pm; simpa [Matrix.transpose_mul, hPmT, hA0T] using this
  have hA0P0 : A0 * P0 = 0 := by
    simp only [P0, Matrix.mul_sub, Matrix.mul_one, hA03', sub_self]
  have hP0A0 : P0 * A0 = 0 := by
    have := congrArg Matrix.transpose hA0P0; simpa [Matrix.transpose_mul, hP0T, hA0T] using this
  exact
    { Pp := Pp, Pm := Pm, P0 := P0
      hPpT := hPpT, hPmT := hPmT, hP0T := hP0T
      hPp_sq := hPp_sq, hPm_sq := hPm_sq, hP0_sq := hP0_sq
      hPpm := hPpm, hPmp := hPmp, hPp0 := hPp0, hP0p := hP0p, hPm0 := hPm0, hP0m := hP0m
      hPsum := by ext i j; simp [Pp, Pm, P0]; ring
      hA0Pp := hA0Pp, hPpA0 := hPpA0, hA0Pm := hA0Pm, hPmA0 := hPmA0, hA0P0 := hA0P0, hP0A0 := hP0A0
      hA0_eq := by ext i j; simp [Pp, Pm]; ring
      hA02_eq := by ext i j; simp [Pp, Pm]; ring
      hdimPp := finrank_range_idemp hPp_sq (by
        simp only [Pp, Matrix.trace_smul, Matrix.trace_add, hA02Tr, hA0Tr, smul_eq_mul]; norm_num)
      hdimP0 := finrank_range_idemp hP0_sq (by
        simp only [P0, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hA02Tr]; norm_num) }

private lemma polar_blocks
    (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 7 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 7 → ℝ) (hy : ∑ s, y s * y s = 1)
    (sp : SpecProj (Ay_of A y))
    (z : Fin 7 → ℝ) (hzy : ∑ s, y s * z s = 0) :
    let Az := Ay_of A z
    (sp.Pp * Az * sp.Pp = 0 ∧ sp.Pm * Az * sp.Pm = 0 ∧ sp.P0 * Az * sp.P0 = 0) ∧
    (∀ xp : Fin 24 → ℝ, sp.Pp.mulVec xp = xp →
      (∑ i, sp.Pm.mulVec (Az.mulVec xp) i ^ 2) +
      2 * (∑ i, sp.P0.mulVec (Az.mulVec xp) i ^ 2) = (∑ s, z s * z s) * ∑ i, xp i * xp i) ∧
    (∀ xm : Fin 24 → ℝ, sp.Pm.mulVec xm = xm →
      (∑ i, sp.Pp.mulVec (Az.mulVec xm) i ^ 2) +
      2 * (∑ i, sp.P0.mulVec (Az.mulVec xm) i ^ 2) = (∑ s, z s * z s) * ∑ i, xm i * xm i) := by
  intro Az
  let A0 := Ay_of A y
  have hAzT : Az.transpose = Az := by
    simp only [Az, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hlin : ∀ r : ℝ, Ay_of A (y + r • z) = A0 + r • Az := by
    intro r; ext i j
    simp only [A0, Az, Ay_of, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun s _ => by ring
  have hnorm : ∀ r : ℝ, ∑ s, (y + r • z) s * (y + r • z) s = 1 + r ^ 2 * ∑ s, z s * z s := by
    intro r
    have hex : ∑ s, (y s + r * z s) * (y s + r * z s) =
        (∑ s, y s * y s) + 2 * r * (∑ s, y s * z s) + r ^ 2 * ∑ s, z s * z s := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hex, hy, hzy] using by ring
  have hpol : (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0) = Az) ∧
      (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0 = (∑ s, z s * z s) • A0) := by
    have hentry : ∀ i j : Fin 24,
        (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) i j = Az i j ∧
        (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) i j = ((∑ s, z s * z s) • A0) i j := by
      intro i j
      have hpoly : ∀ r : ℝ,
          ((A0 * A0 * A0) i j - A0 i j) +
          ((A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) i j - Az i j) * r +
          ((A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) i j - ((∑ s, z s * z s) • A0) i j) * r ^ 2 +
          ((Az * Az * Az) i j - ((∑ s, z s * z s) • Az) i j) * r ^ 3 = 0 := by
        intro r
        have h := congrFun (congrFun (hAy3 (y + r • z)) i) j
        rw [hlin r, hnorm r] at h
        have hex : (A0 + r • Az) * (A0 + r • Az) * (A0 + r • Az) =
            (A0 * A0 * A0) +
            r • (A0 * A0 * Az + A0 * Az * A0 + Az * (A0 * A0)) +
            (r ^ 2) • (A0 * (Az * Az) + Az * A0 * Az + (Az * Az) * A0) +
            (r ^ 3) • (Az * Az * Az) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc]
          ext a b; simp; ring
        rw [hex] at h
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢; linarith
      obtain ⟨_, c1, c2, _⟩ := poly3_zero hpoly
      exact ⟨by linarith, by linarith⟩
    exact ⟨by ext i j; exact (hentry i j).1, by ext i j; exact (hentry i j).2⟩
  -- Diagonal blocks vanish
  have hpp : sp.Pp * Az * sp.Pp = 0 := by
    have h := congrArg (fun M => sp.Pp * M * sp.Pp) hpol.1
    have e1 : sp.Pp * (A0 * A0 * Az) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (A0 * A0 * Az) * sp.Pp = ((sp.Pp * A0) * A0) * Az * sp.Pp := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hPpA0, sp.hPpA0]
    have e2 : sp.Pp * (A0 * Az * A0) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (A0 * Az * A0) * sp.Pp = (sp.Pp * A0) * Az * (A0 * sp.Pp) := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hPpA0, sp.hA0Pp]
    have e3 : sp.Pp * (Az * (A0 * A0)) * sp.Pp = sp.Pp * Az * sp.Pp := by
      calc sp.Pp * (Az * (A0 * A0)) * sp.Pp = sp.Pp * Az * (A0 * (A0 * sp.Pp)) := by simp only [Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pp := by rw [sp.hA0Pp, sp.hA0Pp]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have hmm : sp.Pm * Az * sp.Pm = 0 := by
    have h := congrArg (fun M => sp.Pm * M * sp.Pm) hpol.1
    have e1 : sp.Pm * (A0 * A0 * Az) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (A0 * A0 * Az) * sp.Pm = ((sp.Pm * A0) * A0) * Az * sp.Pm := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hPmA0, Matrix.neg_mul, sp.hPmA0, neg_neg]
    have e2 : sp.Pm * (A0 * Az * A0) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (A0 * Az * A0) * sp.Pm = (sp.Pm * A0) * Az * (A0 * sp.Pm) := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hPmA0, sp.hA0Pm]; simp
    have e3 : sp.Pm * (Az * (A0 * A0)) * sp.Pm = sp.Pm * Az * sp.Pm := by
      calc sp.Pm * (Az * (A0 * A0)) * sp.Pm = sp.Pm * Az * (A0 * (A0 * sp.Pm)) := by simp only [Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pm := by rw [sp.hA0Pm, Matrix.mul_neg, sp.hA0Pm, neg_neg]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢; linarith
  have h00 : sp.P0 * Az * sp.P0 = 0 := by
    have h := congrArg (fun M => sp.P0 * M * sp.P0) hpol.1
    have e1 : sp.P0 * (A0 * A0 * Az) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * A0 * Az) * sp.P0 = (sp.P0 * A0) * A0 * Az * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e2 : sp.P0 * (A0 * Az * A0) * sp.P0 = 0 := by
      calc sp.P0 * (A0 * Az * A0) * sp.P0 = (sp.P0 * A0) * Az * A0 * sp.P0 := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hP0A0]; simp
    have e3 : sp.P0 * (Az * (A0 * A0)) * sp.P0 = 0 := by
      calc sp.P0 * (Az * (A0 * A0)) * sp.P0 = sp.P0 * Az * A0 * (A0 * sp.P0) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [sp.hA0P0]; simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, e2, e3, add_zero, add_zero] at h
    exact h.symm
  -- Helper to compute <u, P * Az * Q * Az * P u> = |Q (Az u)|^2 when P u = u
  have hquad_PQP : ∀ (P Q : Matrix (Fin 24) (Fin 24) ℝ),
      P.transpose = P → Q.transpose = Q → Q * Q = Q →
      ∀ u : Fin 24 → ℝ, P.mulVec u = u →
      ∑ i, u i * (P * Az * Q * Az * P).mulVec u i = ∑ i, Q.mulVec (Az.mulVec u) i ^ 2 := by
    intro P Q hPT hQT hQsq u hu
    have hmv : (P * Az * Q * Az * P).mulVec u = P.mulVec (Az.mulVec (Q.mulVec (Az.mulVec u))) := by
      simp only [← Matrix.mulVec_mulVec, hu]
    rw [hmv]
    have h1 : ∑ i, u i * P.mulVec (Az.mulVec (Q.mulVec (Az.mulVec u))) i =
        ∑ i, u i * Az.mulVec (Q.mulVec (Az.mulVec u)) i := by
      rw [← dot_mulVec_symm hPT, hu]
    have h2 : ∑ i, u i * Az.mulVec (Q.mulVec (Az.mulVec u)) i =
        ∑ i, Az.mulVec u i * Q.mulVec (Az.mulVec u) i := by
      rw [← dot_mulVec_symm hAzT]
    have h3 : ∑ i, Az.mulVec u i * Q.mulVec (Az.mulVec u) i = ∑ i, Q.mulVec (Az.mulVec u) i ^ 2 := by
      simp_rw [sq]; exact (dot_idemp_sq hQT hQsq (Az.mulVec u)).symm
    rw [h1, h2, h3]
  refine ⟨⟨hpp, hmm, h00⟩, ?_, ?_⟩
  · -- Norm identity on Pp
    intro xp hxp
    have h2 := congrArg (fun M => sp.Pp * M * sp.Pp) hpol.2
    have e1 : sp.Pp * (A0 * (Az * Az)) * sp.Pp = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
      calc sp.Pp * (A0 * (Az * Az)) * sp.Pp
          = (sp.Pp * A0) * Az * 1 * Az * sp.Pp := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = sp.Pp * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pp := by rw [sp.hPpA0, ← sp.hPsum]
        _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp + sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by rw [hpp]; simp
    have e3 : sp.Pp * ((Az * Az) * A0) * sp.Pp = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
      calc sp.Pp * ((Az * Az) * A0) * sp.Pp
          = sp.Pp * Az * 1 * Az * (A0 * sp.Pp) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = sp.Pp * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pp := by rw [sp.hA0Pp, ← sp.hPsum]
        _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp + sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = sp.Pp * Az * sp.Pm * Az * sp.Pp + sp.Pp * Az * sp.P0 * Az * sp.Pp := by rw [hpp]; simp
    have emid : sp.Pp * (Az * A0 * Az) * sp.Pp = -(sp.Pp * Az * sp.Pm * Az * sp.Pp) := by
      have hsub : sp.Pp * (Az * A0 * Az) * sp.Pp = sp.Pp * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pp :=
        congrArg (fun M => sp.Pp * (Az * M * Az) * sp.Pp) sp.hA0_eq
      calc sp.Pp * (Az * A0 * Az) * sp.Pp = sp.Pp * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pp := hsub
        _ = (sp.Pp * Az * sp.Pp) * Az * sp.Pp - sp.Pp * Az * sp.Pm * Az * sp.Pp := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = -(sp.Pp * Az * sp.Pm * Az * sp.Pp) := by rw [hpp]; simp
    have erhs : sp.Pp * ((∑ s, z s * z s) • A0) * sp.Pp = (∑ s, z s * z s) • sp.Pp := by
      rw [Matrix.mul_smul, Matrix.smul_mul, sp.hPpA0, sp.hPp_sq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h2
    have hmat : sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp) = (∑ s, z s * z s) • sp.Pp := by
      ext i j; have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
    have hev : ∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp)).mulVec xp i =
        ∑ i, xp i * ((∑ s, z s * z s) • sp.Pp).mulVec xp i := by rw [hmat]
    have hL : ∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp + (2 : ℝ) • (sp.Pp * Az * sp.P0 * Az * sp.Pp)).mulVec xp i =
        (∑ i, xp i * (sp.Pp * Az * sp.Pm * Az * sp.Pp).mulVec xp i) +
        2 * (∑ i, xp i * (sp.Pp * Az * sp.P0 * Az * sp.Pp).mulVec xp i) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, xp i * ((∑ s, z s * z s) • sp.Pp).mulVec xp i = (∑ s, z s * z s) * ∑ i, xp i * xp i := by
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hxp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR, hquad_PQP sp.Pp sp.Pm sp.hPpT sp.hPmT sp.hPm_sq xp hxp,
      hquad_PQP sp.Pp sp.P0 sp.hPpT sp.hP0T sp.hP0_sq xp hxp] at hev
    exact hev
  · -- Norm identity on Pm
    intro xm hxm
    have h2 := congrArg (fun M => sp.Pm * M * sp.Pm) hpol.2
    have e1 : sp.Pm * (A0 * (Az * Az)) * sp.Pm = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
      calc sp.Pm * (A0 * (Az * Az)) * sp.Pm
          = (sp.Pm * A0) * Az * 1 * Az * sp.Pm := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = -(sp.Pm * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pm) := by rw [sp.hPmA0, ← sp.hPsum]; simp
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + (sp.Pm * Az * sp.Pm) * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by rw [hmm]; simp
    have e3 : sp.Pm * ((Az * Az) * A0) * sp.Pm = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
      calc sp.Pm * ((Az * Az) * A0) * sp.Pm
          = sp.Pm * Az * 1 * Az * (A0 * sp.Pm) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = -(sp.Pm * Az * (sp.Pp + sp.Pm + sp.P0) * Az * sp.Pm) := by rw [sp.hA0Pm, ← sp.hPsum]; simp
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + (sp.Pm * Az * sp.Pm) * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = -(sp.Pm * Az * sp.Pp * Az * sp.Pm + sp.Pm * Az * sp.P0 * Az * sp.Pm) := by rw [hmm]; simp
    have emid : sp.Pm * (Az * A0 * Az) * sp.Pm = sp.Pm * Az * sp.Pp * Az * sp.Pm := by
      have hsub : sp.Pm * (Az * A0 * Az) * sp.Pm = sp.Pm * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pm :=
        congrArg (fun M => sp.Pm * (Az * M * Az) * sp.Pm) sp.hA0_eq
      calc sp.Pm * (Az * A0 * Az) * sp.Pm = sp.Pm * (Az * (sp.Pp - sp.Pm) * Az) * sp.Pm := hsub
        _ = sp.Pm * Az * sp.Pp * Az * sp.Pm - (sp.Pm * Az * sp.Pm) * Az * sp.Pm := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = sp.Pm * Az * sp.Pp * Az * sp.Pm := by rw [hmm]; simp
    have erhs : sp.Pm * ((∑ s, z s * z s) • A0) * sp.Pm = -((∑ s, z s * z s) • sp.Pm) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, sp.hPmA0, Matrix.neg_mul, sp.hPm_sq, smul_neg]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e1, emid, e3, erhs] at h2
    have hmat : sp.Pm * Az * sp.Pp * Az * sp.Pm + (2 : ℝ) • (sp.Pm * Az * sp.P0 * Az * sp.Pm) = (∑ s, z s * z s) • sp.Pm := by
      ext i j; have hij := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
    have hev : ∑ i, xm i * (sp.Pm * Az * sp.Pp * Az * sp.Pm + (2 : ℝ) • (sp.Pm * Az * sp.P0 * Az * sp.Pm)).mulVec xm i =
        ∑ i, xm i * ((∑ s, z s * z s) • sp.Pm).mulVec xm i := by rw [hmat]
    have hL : ∑ i, xm i * (sp.Pm * Az * sp.Pp * Az * sp.Pm + (2 : ℝ) • (sp.Pm * Az * sp.P0 * Az * sp.Pm)).mulVec xm i =
        (∑ i, xm i * (sp.Pm * Az * sp.Pp * Az * sp.Pm).mulVec xm i) +
        2 * (∑ i, xm i * (sp.Pm * Az * sp.P0 * Az * sp.Pm).mulVec xm i) := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, xm i * ((∑ s, z s * z s) • sp.Pm).mulVec xm i = (∑ s, z s * z s) * ∑ i, xm i * xm i := by
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hxm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR, hquad_PQP sp.Pm sp.Pp sp.hPmT sp.hPpT sp.hPp_sq xm hxm,
      hquad_PQP sp.Pm sp.P0 sp.hPmT sp.hP0T sp.hP0_sq xm hxm] at hev
    exact hev

private lemma pform_add_symm {M : Matrix (Fin 24) (Fin 24) ℝ} (hMT : M.transpose = M)
    (u w : Fin 24 → ℝ) :
    (∑ i, ∑ j, M i j * (u + w) i * (u + w) j) =
      (∑ i, ∑ j, M i j * u i * u j) + 2 * (∑ i, (M.mulVec u i) * w i) + (∑ i, ∑ j, M i j * w i * w j) := by
  have hsw : ∑ i, ∑ j, M i j * w i * u j = ∑ i, ∑ j, M i j * u i * w j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hMT i) j; rw [hji]; ring
  have hmv : ∑ i, (M.mulVec u i) * w i = ∑ i, ∑ j, M i j * u i * w j := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hMT i) j; rw [hji]
  have hex : ∑ i, ∑ j, M i j * (u + w) i * (u + w) j =
      (∑ i, ∑ j, M i j * u i * u j) + (∑ i, ∑ j, M i j * u i * w j) +
      (∑ i, ∑ j, M i j * w i * u j) + (∑ i, ∑ j, M i j * w i * w j) := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hex, hsw, hmv]; ring

private lemma pform_diag_zero {P M : Matrix (Fin 24) (Fin 24) ℝ}
    (hPT : P.transpose = P) (hPM : P * M * P = 0)
    (u : Fin 24 → ℝ) (hu : P.mulVec u = u) :
    ∑ i, ∑ j, M i j * u i * u j = 0 := by
  have h1 : ∑ i, ∑ j, M i j * u i * u j = ∑ i, u i * (P * M * P).mulVec u i := by
    have hmv : (P * M * P).mulVec u = P.mulVec (M.mulVec u) := by
      simp only [← Matrix.mulVec_mulVec, hu]
    rw [hmv, ← dot_mulVec_symm hPT, hu]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, hPM, Matrix.zero_mulVec]; simp

private lemma qy_vanish
    (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ)
    (Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ)
    (y : Fin 7 → ℝ) (hy : ∑ s, y s * y s = 1)
    (sp : SpecProj (Ay_of A y))
    (hOT2 : ∀ x : Fin 24 → ℝ, ∑ i, (∑ j, Ay_of A y i j * x j) * (∑ a, y a * gqform Q a x i) = 0)
    (hOT5 : ∀ x : Fin 24 → ℝ, ∑ i, (∑ j, (Ay_of A y * Ay_of A y) i j * x j) * (∑ a, y a * gqform Q a x i) =
      2 * (∑ s, y s * y s) * ∑ a, y a * qform Q a x) :
    (∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → ∑ a, y a * qform Q a (xp + x0) = 0) ∧
    (∀ xm x0, sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 → ∑ a, y a * qform Q a (xm + x0) = 0) ∧
    (∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → ∑ a, y a * qform Q a (xp + xm) = 0) := by
  let A0 := Ay_of A y
  refine ⟨?_, ?_, ?_⟩
  · intro xp x0 hxp hx0
    have hA1 : A0.mulVec (xp + x0) = xp := by
      rw [Matrix.mulVec_add, ← hxp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hxp]
    have hA2 : (A0 * A0).mulVec (xp + x0) = xp := by
      rw [← Matrix.mulVec_mulVec, hA1, ← hxp, Matrix.mulVec_mulVec, sp.hA0Pp, hxp]
    have e1 := hOT2 (xp + x0); have e2 := hOT5 (xp + x0); rw [hy, mul_one] at e2
    change ∑ i, A0.mulVec (xp + x0) i * _ = 0 at e1
    change ∑ i, (A0 * A0).mulVec (xp + x0) i * _ = _ at e2
    rw [hA1] at e1; rw [hA2] at e2; linarith
  · intro xm x0 hxm hx0
    have hA1 : A0.mulVec (xm + x0) = -xm := by
      rw [Matrix.mulVec_add, ← hxm, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pm, sp.hA0P0, Matrix.neg_mulVec, Matrix.zero_mulVec, add_zero, hxm]
    have hA2 : (A0 * A0).mulVec (xm + x0) = xm := by
      rw [← Matrix.mulVec_mulVec, hA1, Matrix.mulVec_neg, ← hxm, Matrix.mulVec_mulVec,
        sp.hA0Pm, Matrix.neg_mulVec, neg_neg, hxm]
    have e1 := hOT2 (xm + x0); have e2 := hOT5 (xm + x0); rw [hy, mul_one] at e2
    change ∑ i, A0.mulVec (xm + x0) i * _ = 0 at e1
    change ∑ i, (A0 * A0).mulVec (xm + x0) i * _ = _ at e2
    rw [hA1] at e1; rw [hA2] at e2
    have hneg : ∑ i, (-xm) i * (∑ a, y a * gqform Q a (xm + x0) i) =
        -(∑ i, xm i * ∑ a, y a * gqform Q a (xm + x0) i) := by simp [Finset.sum_neg_distrib]
    rw [hneg] at e1; linarith
  · intro xp xm hxp hxm
    have hA2 : (A0 * A0).mulVec (xp + xm) = xp + xm := by
      rw [sp.hA02_eq, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        ← hxp, ← hxm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hPp_sq, sp.hPpm, sp.hPmp, sp.hPm_sq]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, hxp, hxm]
    have e2 := hOT5 (xp + xm); rw [hy, mul_one] at e2
    change ∑ i, (A0 * A0).mulVec (xp + xm) i * _ = _ at e2
    rw [hA2] at e2
    have heul : ∑ i, (xp + xm) i * (∑ a, y a * gqform Q a (xp + xm) i) =
        3 * ∑ a, y a * qform Q a (xp + xm) := by
      simp only [gqform, qform, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    linarith

-- Step 5 & 6: vt 0 = 0 and vt t.succ vanishes on im Pp and im Pm
private lemma vt_vanish_0pm
    (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 7 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 7 → ℝ) (hy : ∑ s, y s * y s = 1)
    (R : Matrix (Fin 7) (Fin 7) ℝ) (hRorth : R.transpose * R = 1) (hR0 : ∀ s, R s 0 = y s)
    (sp : SpecProj (Ay_of A y))
    (vt : Fin 7 → (Fin 24 → ℝ))
    (hqy : (Fin 24 → ℝ) → ℝ)
    (hqy_rot : ∀ x : Fin 24 → ℝ, hqy x = ∑ t : Fin 7, (∑ i, vt t i * x i) * pform (fun r => ∑ s, R s r • A s) t x)
    (hqy_p0 : ∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → hqy (xp + x0) = 0)
    (hqy_m0 : ∀ xm x0, sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 → hqy (xm + x0) = 0)
    (hqy_pm : ∀ xp xm, sp.Pp.mulVec xp = xp → sp.Pm.mulVec xm = xm → hqy (xp + xm) = 0) :
    (∀ i : Fin 24, vt 0 i = 0) ∧
    (∀ (t : Fin 6) (xp : Fin 24 → ℝ), sp.Pp.mulVec xp = xp → ∑ i, vt t.succ i * xp i = 0) ∧
    (∀ (t : Fin 6) (xm : Fin 24 → ℝ), sp.Pm.mulVec xm = xm → ∑ i, vt t.succ i * xm i = 0) := by
  let At : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ := fun r => ∑ s, R s r • A s
  have hqy_rot' : ∀ x : Fin 24 → ℝ, hqy x = ∑ t : Fin 7, (∑ i, vt t i * x i) * pform At t x := hqy_rot
  have hAt0 : At 0 = Ay_of A y := by
    simp only [At, Ay_of]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  have hAtT : ∀ r, (At r).transpose = At r := fun r => by
    simp only [At, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hR_orth0 : ∀ t : Fin 7, t ≠ 0 → ∑ s, y s * R s t = 0 := by
    intro t ht
    have h := congrFun (congrFun hRorth 0) t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ht.symm, ite_false] at h
    rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  have hp_dp : ∀ t : Fin 7, t ≠ 0 → ∀ xp, sp.Pp.mulVec xp = xp → pform At t xp = 0 := fun t ht xp hxp =>
    pform_diag_zero sp.hPpT (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.1 xp hxp
  have hp_dm : ∀ t : Fin 7, t ≠ 0 → ∀ xm, sp.Pm.mulVec xm = xm → pform At t xm = 0 := fun t ht xm hxm =>
    pform_diag_zero sp.hPmT (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.2.1 xm hxm
  have hp_d0 : ∀ t : Fin 7, t ≠ 0 → ∀ x0, sp.P0.mulVec x0 = x0 → pform At t x0 = 0 := fun t ht x0 hx0 =>
    pform_diag_zero sp.hP0T (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.2.2 x0 hx0
  have hp_smul : ∀ (t : Fin 7) (r : ℝ) (u : Fin 24 → ℝ), pform At t (r • u) = r ^ 2 * pform At t u := fun t r u => by
    simp only [pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hp0_p0 : ∀ xp x0 : Fin 24 → ℝ, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 →
      pform At 0 (xp + x0) = ∑ i, xp i * xp i := by
    intro xp x0 hxp hx0
    have h1 : (Ay_of A y).mulVec (xp + x0) = xp := by
      rw [Matrix.mulVec_add, ← hxp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hxp]
    have h2 : ∑ i, x0 i * xp i = 0 := by
      rw [← hxp, ← hx0, dot_mulVec_symm sp.hP0T x0, Matrix.mulVec_mulVec, sp.hP0p, Matrix.zero_mulVec]; simp
    have h3 : pform At 0 (xp + x0) = ∑ i, (xp + x0) i * (Ay_of A y).mulVec (xp + x0) i := by
      simp only [pform, hAt0, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h1]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h2, add_zero]
  -- vt 0 on Pp and Pm
  have hvt0_p : ∀ xp, sp.Pp.mulVec xp = xp → ∑ i, vt 0 i * xp i = 0 := by
    intro xp hxp; by_cases hxp0 : xp = 0
    · simp [hxp0]
    · have hpos := vec_pos_of_ne_zero hxp0
      have hq := hqy_p0 xp 0 hxp (by simp); rw [add_zero, hqy_rot] at hq
      rw [Finset.sum_eq_single 0 (fun t _ ht => by rw [hp_dp t ht xp hxp, mul_zero]) (by simp)] at hq
      have hp0 := hp0_p0 xp 0 hxp (by simp); rw [add_zero] at hp0; rw [hp0] at hq; nlinarith
  have hvt0_m : ∀ xm, sp.Pm.mulVec xm = xm → ∑ i, vt 0 i * xm i = 0 := by
    intro xm hxm; by_cases hxm0 : xm = 0
    · simp [hxm0]
    · have hpos := vec_pos_of_ne_zero hxm0
      have hq := hqy_m0 xm 0 hxm (by simp); rw [add_zero, hqy_rot] at hq
      rw [Finset.sum_eq_single 0 (fun t _ ht => by rw [hp_dm t ht xm hxm, mul_zero]) (by simp)] at hq
      have hp0 : pform At 0 xm = -(∑ i, xm i * xm i) := by
        have h1 : (Ay_of A y).mulVec xm = -xm := by
          rw [← hxm, Matrix.mulVec_mulVec, sp.hA0Pm, Matrix.neg_mulVec, hxm]
        have h2 : pform At 0 xm = ∑ i, xm i * (Ay_of A y).mulVec xm i := by
          simp only [pform, hAt0, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h2, h1]; simp [Finset.sum_neg_distrib]
      rw [hp0] at hq; nlinarith
  -- (2,0,1) identity
  have h201 : ∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 →
      (∑ i, vt 0 i * x0 i) * (∑ i, xp i * xp i) +
      2 * ∑ t : Fin 6, (∑ i, vt t.succ i * xp i) * (∑ i, ((At t.succ).mulVec xp i) * x0 i) = 0 := by
    intro xp x0 hxp hx0
    have hpoly : ∀ r : ℝ,
        0 +
        (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * (∑ i, ((At t.succ).mulVec xp i) * x0 i)) * r +
        ((∑ i, vt 0 i * x0 i) * (∑ i, xp i * xp i) +
          2 * ∑ t : Fin 6, (∑ i, vt t.succ i * xp i) * (∑ i, ((At t.succ).mulVec xp i) * x0 i)) * r ^ 2 = 0 := by
      intro r
      have hq := hqy_p0 (r • xp) x0 (by rw [Matrix.mulVec_smul, hxp]) hx0
      rw [hqy_rot', Fin.sum_univ_succ] at hq
      have h0_v : ∑ i, vt 0 i * (r • xp + x0) i = ∑ i, vt 0 i * x0 i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        have : ∑ i, vt 0 i * (r * xp i) = r * ∑ i, vt 0 i * xp i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hvt0_p xp hxp, mul_zero, zero_add]
      have h0_p : pform At 0 (r • xp + x0) = r ^ 2 * ∑ i, xp i * xp i := by
        rw [hp0_p0 (r • xp) x0 (by rw [Matrix.mulVec_smul, hxp]) hx0]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have ht_p : ∀ t : Fin 6, pform At t.succ (r • xp + x0) = 2 * r * ∑ i, ((At t.succ).mulVec xp i) * x0 i := fun t => by
        change ∑ i, ∑ j, At t.succ i j * (r • xp + x0) i * (r • xp + x0) j = _
        rw [pform_add_symm (hAtT t.succ)]
        have h1 : ∑ i, ∑ j, At t.succ i j * (r • xp) i * (r • xp) j = 0 := by
          change pform At t.succ (r • xp) = 0; rw [hp_smul, hp_dp t.succ (Fin.succ_ne_zero t) xp hxp, mul_zero]
        have h2 : ∑ i, ∑ j, At t.succ i j * x0 i * x0 j = 0 := hp_d0 t.succ (Fin.succ_ne_zero t) x0 hx0
        rw [h1, h2, zero_add, add_zero, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have ht_v : ∀ t : Fin 6, ∑ i, vt t.succ i * (r • xp + x0) i =
          r * (∑ i, vt t.succ i * xp i) + ∑ i, vt t.succ i * x0 i := fun t => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h0_v, h0_p] at hq; simp_rw [ht_v, ht_p] at hq
      have hsum_t : ∑ t : Fin 6, (r * (∑ i, vt t.succ i * xp i) + ∑ i, vt t.succ i * x0 i) *
            (2 * r * ∑ i, ((At t.succ).mulVec xp i) * x0 i) =
          (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * (∑ i, ((At t.succ).mulVec xp i) * x0 i)) * r +
          (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * xp i) * (∑ i, ((At t.succ).mulVec xp i) * x0 i)) * r ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum_t] at hq; linarith
    exact (poly2_zero hpoly).2.2
  have hvt0_0 : ∀ x0, sp.P0.mulVec x0 = x0 → ∑ i, vt 0 i * x0 i = 0 := by
    let L : LinearMap.range sp.Pp.toLin' →ₗ[ℝ] (Fin 6 → ℝ) :=
      { toFun := fun u t => ∑ i, vt t.succ i * u.1 i
        map_add' := fun u w => by ext t; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u => by ext t; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    have hlt : Module.finrank ℝ (Fin 6 → ℝ) < Module.finrank ℝ (LinearMap.range sp.Pp.toLin') := by
      rw [sp.hdimPp, Module.finrank_fin_fun]; norm_num
    obtain ⟨u, hune, hLu⟩ := exists_nonzero_ker_of_finrank_lt L hlt
    have hup : sp.Pp.mulVec u.1 = u.1 := by
      obtain ⟨w, hw⟩ := u.2; rw [← hw]; change sp.Pp.mulVec (sp.Pp.mulVec w) = sp.Pp.mulVec w
      rw [Matrix.mulVec_mulVec, sp.hPp_sq]
    have hupos := vec_pos_of_ne_zero (fun h0 => hune (Subtype.ext h0))
    intro x0 hx0
    have h := h201 u.1 x0 hup hx0
    have hzero : ∀ t : Fin 6, ∑ i, vt t.succ i * u.1 i = 0 := fun t => congrFun hLu t
    simp_rw [hzero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h; nlinarith
  have hvt0 : ∀ i : Fin 24, vt 0 i = 0 := by
    intro i; set ei : Fin 24 → ℝ := Pi.single i 1
    have hdec : ei = sp.Pp.mulVec ei + sp.Pm.mulVec ei + sp.P0.mulVec ei := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    have h1 := hvt0_p (sp.Pp.mulVec ei) (by rw [Matrix.mulVec_mulVec, sp.hPp_sq])
    have h2 := hvt0_m (sp.Pm.mulVec ei) (by rw [Matrix.mulVec_mulVec, sp.hPm_sq])
    have h3 := hvt0_0 (sp.P0.mulVec ei) (by rw [Matrix.mulVec_mulVec, sp.hP0_sq])
    have hsum : ∑ j, vt 0 j * ei j = 0 := by
      rw [hdec]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, h3, add_zero]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [ei, Pi.single_eq_of_ne hj]) (by simp)] at hsum
    simpa [ei] using hsum
  -- Helper: given u in eigenspace P and w in eigenspace Q (with P,Q distinct) and hqy (r u + w) = 0,
  -- conclude sum_t <vt t.succ, u> <At t.succ u, w> = 0
  have hcross_zero : ∀ (P Q : Matrix (Fin 24) (Fin 24) ℝ)
      (hpP : ∀ t : Fin 7, t ≠ 0 → ∀ u, P.mulVec u = u → pform At t u = 0)
      (hpQ : ∀ t : Fin 7, t ≠ 0 → ∀ w, Q.mulVec w = w → pform At t w = 0)
      (hqPQ : ∀ u w, P.mulVec u = u → Q.mulVec w = w → hqy (u + w) = 0)
      (u w : Fin 24 → ℝ), P.mulVec u = u → Q.mulVec w = w →
      ∑ t : Fin 6, (∑ i, vt t.succ i * u i) * (∑ i, ((At t.succ).mulVec u i) * w i) = 0 := by
    intro P Q hpP hpQ hqPQ u w hu hw
    have hpoly : ∀ r : ℝ,
        0 +
        (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * w i) * (∑ i, ((At t.succ).mulVec u i) * w i)) * r +
        (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * u i) * (∑ i, ((At t.succ).mulVec u i) * w i)) * r ^ 2 = 0 := by
      intro r
      have hq := hqPQ (r • u) w (by rw [Matrix.mulVec_smul, hu]) hw
      rw [hqy_rot', Fin.sum_univ_succ] at hq
      simp_rw [hvt0, zero_mul, Finset.sum_const_zero, zero_mul, zero_add] at hq
      have ht_p : ∀ t : Fin 6, pform At t.succ (r • u + w) = 2 * r * ∑ i, ((At t.succ).mulVec u i) * w i := fun t => by
        change ∑ i, ∑ j, At t.succ i j * (r • u + w) i * (r • u + w) j = _
        rw [pform_add_symm (hAtT t.succ)]
        have h1 : ∑ i, ∑ j, At t.succ i j * (r • u) i * (r • u) j = 0 := by
          change pform At t.succ (r • u) = 0; rw [hp_smul, hpP t.succ (Fin.succ_ne_zero t) u hu, mul_zero]
        have h2 : ∑ i, ∑ j, At t.succ i j * w i * w j = 0 := hpQ t.succ (Fin.succ_ne_zero t) w hw
        rw [h1, h2, zero_add, add_zero, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have ht_v : ∀ t : Fin 6, ∑ i, vt t.succ i * (r • u + w) i =
          r * (∑ i, vt t.succ i * u i) + ∑ i, vt t.succ i * w i := fun t => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [ht_v, ht_p] at hq
      have hsum_t : ∑ t : Fin 6, (r * (∑ i, vt t.succ i * u i) + ∑ i, vt t.succ i * w i) *
            (2 * r * ∑ i, ((At t.succ).mulVec u i) * w i) =
          (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * w i) * (∑ i, ((At t.succ).mulVec u i) * w i)) * r +
          (2 * ∑ t : Fin 6, (∑ i, vt t.succ i * u i) * (∑ i, ((At t.succ).mulVec u i) * w i)) * r ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum_t] at hq; linarith
    linarith [(poly2_zero hpoly).2.2]
  -- Helper: from cross_zero to Q (Az u) = 0
  have hproj_Az_zero : ∀ (Q : Matrix (Fin 24) (Fin 24) ℝ), Q.transpose = Q → Q * Q = Q →
      ∀ (u : Fin 24 → ℝ),
      let z : Fin 7 → ℝ := fun s => ∑ t : Fin 6, (∑ i, vt t.succ i * u i) * R s t.succ
      (∀ w, Q.mulVec w = w → ∑ t : Fin 6, (∑ i, vt t.succ i * u i) * (∑ i, ((At t.succ).mulVec u i) * w i) = 0) →
      Q.mulVec ((Ay_of A z).mulVec u) = 0 := by
    intro Q hQT hQsq u z hcr
    have hAz : Ay_of A z = ∑ t : Fin 6, (∑ i, vt t.succ i * u i) • At t.succ := by
      ext i j; simp only [Ay_of, At, z, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun k _ => by ring
    ext i; set ei : Fin 24 → ℝ := Pi.single i 1
    have h := hcr (Q.mulVec ei) (by rw [Matrix.mulVec_mulVec, hQsq])
    have heq : ∑ j, ((Ay_of A z).mulVec u j) * Q.mulVec ei j =
        ∑ t : Fin 6, (∑ k, vt t.succ k * u k) * ∑ j, ((At t.succ).mulVec u j) * Q.mulVec ei j := by
      rw [hAz]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [← heq, ← dot_mulVec_symm hQT ((Ay_of A z).mulVec u) ei] at h
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [ei, Pi.single_eq_of_ne hj]) (by simp)] at h
    simpa [ei] using h
  refine ⟨hvt0, ?_, ?_⟩
  · intro t0 xp hxp; by_cases hxp0 : xp = 0
    · simp [hxp0]
    · have hpos := vec_pos_of_ne_zero hxp0
      set z : Fin 7 → ℝ := fun s => ∑ t : Fin 6, (∑ i, vt t.succ i * xp i) * R s t.succ
      have hzy : ∑ s, y s * z s = 0 := by
        simp only [z, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun t _ => by
          have : ∑ s, y s * ((∑ i, vt t.succ i * xp i) * R s t.succ) =
              (∑ i, vt t.succ i * xp i) * ∑ s, y s * R s t.succ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [this, hR_orth0 t.succ (Fin.succ_ne_zero t), mul_zero]
      have hP0_z := hproj_Az_zero sp.P0 sp.hP0T sp.hP0_sq xp (fun x0 hx0 => hcross_zero sp.Pp sp.P0 hp_dp hp_d0 hqy_p0 xp x0 hxp hx0)
      have hPm_z := hproj_Az_zero sp.Pm sp.hPmT sp.hPm_sq xp (fun xm hxm => hcross_zero sp.Pp sp.Pm hp_dp hp_dm hqy_pm xp xm hxp hxm)
      have hn := (polar_blocks A hAT hAy3 y hy sp z hzy).2.1 xp hxp
      rw [hPm_z, hP0_z, orth7_norm_tail hRorth] at hn
      simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, add_zero] at hn
      have hsum0 : ∑ t : Fin 6, (∑ i, vt t.succ i * xp i) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hsum0 t0 (Finset.mem_univ t0))
  · intro t0 xm hxm; by_cases hxm0 : xm = 0
    · simp [hxm0]
    · have hpos := vec_pos_of_ne_zero hxm0
      set z : Fin 7 → ℝ := fun s => ∑ t : Fin 6, (∑ i, vt t.succ i * xm i) * R s t.succ
      have hzy : ∑ s, y s * z s = 0 := by
        simp only [z, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun t _ => by
          have : ∑ s, y s * ((∑ i, vt t.succ i * xm i) * R s t.succ) =
              (∑ i, vt t.succ i * xm i) * ∑ s, y s * R s t.succ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [this, hR_orth0 t.succ (Fin.succ_ne_zero t), mul_zero]
      have hP0_z := hproj_Az_zero sp.P0 sp.hP0T sp.hP0_sq xm (fun x0 hx0 => hcross_zero sp.Pm sp.P0 hp_dm hp_d0 hqy_m0 xm x0 hxm hx0)
      have hPp_z := hproj_Az_zero sp.Pp sp.hPpT sp.hPp_sq xm (fun xp hxp =>
        hcross_zero sp.Pm sp.Pp hp_dm hp_dp (fun a b ha hb => by rw [add_comm]; exact hqy_pm b a hb ha) xm xp hxm hxp)
      have hn := (polar_blocks A hAT hAy3 y hy sp z hzy).2.2 xm hxm
      rw [hPp_z, hP0_z, orth7_norm_tail hRorth] at hn
      simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, add_zero] at hn
      have hsum0 : ∑ t : Fin 6, (∑ i, vt t.succ i * xm i) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hsum0 t0 (Finset.mem_univ t0))

-- Step 7a: Compute gqy (xp + x0) = 2 * Pm (Au xp)
private lemma gqy_at_p0
    (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ)
    (Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hQ1 : ∀ a i j k, Q a i j k = Q a j i k)
    (hQ2 : ∀ a i j k, Q a i j k = Q a i k j)
    (hAy3 : ∀ y : Fin 7 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 7 → ℝ) (hy : ∑ s, y s * y s = 1)
    (R : Matrix (Fin 7) (Fin 7) ℝ) (hRorth : R.transpose * R = 1) (hR0 : ∀ s, R s 0 = y s)
    (sp : SpecProj (Ay_of A y))
    (vt : Fin 7 → (Fin 24 → ℝ))
    (hqy_rot : ∀ x : Fin 24 → ℝ, ∑ a, y a * qform Q a x = ∑ t : Fin 7, (∑ i, vt t i * x i) * pform (fun r => ∑ s, R s r • A s) t x)
    (hqy_p0 : ∀ xp x0, sp.Pp.mulVec xp = xp → sp.P0.mulVec x0 = x0 → ∑ a, y a * qform Q a (xp + x0) = 0)
    (hqy_m0 : ∀ xm x0, sp.Pm.mulVec xm = xm → sp.P0.mulVec x0 = x0 → ∑ a, y a * qform Q a (xm + x0) = 0)
    (hvt0 : ∀ i : Fin 24, vt 0 i = 0)
    (hvt_p : ∀ (t : Fin 6) (xp : Fin 24 → ℝ), sp.Pp.mulVec xp = xp → ∑ i, vt t.succ i * xp i = 0)
    (hvt_m : ∀ (t : Fin 6) (xm : Fin 24 → ℝ), sp.Pm.mulVec xm = xm → ∑ i, vt t.succ i * xm i = 0)
    (x0 : Fin 24 → ℝ) (hx0 : sp.P0.mulVec x0 = x0)
    (xp : Fin 24 → ℝ) (hxp : sp.Pp.mulVec xp = xp) :
    let u : Fin 7 → ℝ := fun s => ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * R s t.succ
    ∀ i : Fin 24, (∑ a, y a * gqform Q a (xp + x0) i) = 2 * sp.Pm.mulVec ((Ay_of A u).mulVec xp) i := by
  intro u
  let At : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ := fun r => ∑ s, R s r • A s
  have hqy_rot' : ∀ x : Fin 24 → ℝ, ∑ a, y a * qform Q a x = ∑ t : Fin 7, (∑ i, vt t i * x i) * pform At t x := hqy_rot
  let qy : (Fin 24 → ℝ) → ℝ := fun x => ∑ a, y a * qform Q a x
  let gqy : (Fin 24 → ℝ) → (Fin 24 → ℝ) := fun x i => ∑ a, y a * gqform Q a x i
  have hAtT : ∀ r, (At r).transpose = At r := fun r => by
    simp only [At, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hR_orth0 : ∀ t : Fin 7, t ≠ 0 → ∑ s, y s * R s t = 0 := by
    intro t ht
    have h := congrFun (congrFun hRorth 0) t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ht.symm, ite_false] at h
    rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  have hp_dm : ∀ t : Fin 7, t ≠ 0 → ∀ xm, sp.Pm.mulVec xm = xm → pform At t xm = 0 := fun t ht xm hxm =>
    pform_diag_zero sp.hPmT (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.2.1 xm hxm
  have hp_d0 : ∀ t : Fin 7, t ≠ 0 → ∀ w0, sp.P0.mulVec w0 = w0 → pform At t w0 = 0 := fun t ht w0 hw0 =>
    pform_diag_zero sp.hP0T (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.2.2 w0 hw0
  have hAu : Ay_of A u = ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) • At t.succ := by
    ext i j; simp only [Ay_of, At, u, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have hvt_proj : ∀ (t : Fin 6) (x : Fin 24 → ℝ), ∑ i, vt t.succ i * x i = ∑ i, vt t.succ i * sp.P0.mulVec x i := by
    intro t x
    have hdec : x = sp.Pp.mulVec x + sp.Pm.mulVec x + sp.P0.mulVec x := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    conv_lhs => rw [hdec]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      hvt_p t (sp.Pp.mulVec x) (by rw [Matrix.mulVec_mulVec, sp.hPp_sq]),
      hvt_m t (sp.Pm.mulVec x) (by rw [Matrix.mulVec_mulVec, sp.hPm_sq]), zero_add]
  set Qy : Fin 24 → Fin 24 → Fin 24 → ℝ := fun a b c => ∑ s, y s * Q s a b c
  have hQy_q : ∀ w : Fin 24 → ℝ, qy w = ∑ a, ∑ b, ∑ c, Qy a b c * w a * w b * w c := fun w => by
    simp only [qy, qform, Qy, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hQy_g : ∀ w h : Fin 24 → ℝ, 3 * ∑ a, ∑ b, ∑ c, Qy a b c * h a * w b * w c = ∑ i, gqy w i * h i := by
    intro w h; simp only [gqy, gqform, Qy, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have hdir : ∀ h : Fin 24 → ℝ, ∑ i, gqy (xp + x0) i * h i = 2 * ∑ i, sp.Pm.mulVec ((Ay_of A u).mulVec xp) i * h i := by
    intro h
    have hdir_p : ∀ hp, sp.Pp.mulVec hp = hp → ∑ i, gqy (xp + x0) i * hp i = 0 := by
      intro hp hhp
      have hpoly : ∀ r : ℝ,
          qy (xp + x0) + (∑ i, gqy (xp + x0) i * hp i) * r +
          (3 * ∑ a, ∑ b, ∑ c, Qy a b c * hp a * hp b * (xp + x0) c) * r ^ 2 +
          qy hp * r ^ 3 = 0 := by
        intro r
        have hz : qy ((xp + x0) + r • hp) = 0 := by
          have : (xp + x0) + r • hp = (xp + r • hp) + x0 := by ext i; simp; ring
          rw [this]; exact hqy_p0 (xp + r • hp) x0 (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hxp, hhp]) hx0
        rw [hQy_q, symm3_add_smul (S := Qy)
          (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ1])
          (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ2]),
          ← hQy_q, ← hQy_q] at hz
        have hg := congrArg (r * ·) (hQy_g (xp + x0) hp); linarith
      exact (poly3_zero hpoly).2.1
    have hdir_0 : ∀ h0, sp.P0.mulVec h0 = h0 → ∑ i, gqy (xp + x0) i * h0 i = 0 := by
      intro h0 hh0
      have hpoly : ∀ r : ℝ,
          qy (xp + x0) + (∑ i, gqy (xp + x0) i * h0 i) * r +
          (3 * ∑ a, ∑ b, ∑ c, Qy a b c * h0 a * h0 b * (xp + x0) c) * r ^ 2 +
          qy h0 * r ^ 3 = 0 := by
        intro r
        have hz : qy ((xp + x0) + r • h0) = 0 := by
          have : (xp + x0) + r • h0 = xp + (x0 + r • h0) := by ext i; simp; ring
          rw [this]; exact hqy_p0 xp (x0 + r • h0) hxp (by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx0, hh0])
        rw [hQy_q, symm3_add_smul (S := Qy)
          (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ1])
          (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ2]),
          ← hQy_q, ← hQy_q] at hz
        have hg := congrArg (r * ·) (hQy_g (xp + x0) h0); linarith
      exact (poly3_zero hpoly).2.1
    have hdir_m : ∀ hm, sp.Pm.mulVec hm = hm →
        ∑ i, gqy (xp + x0) i * hm i = 2 * ∑ i, ((Ay_of A u).mulVec xp i) * hm i := by
      intro hm hhm
      have hAu_x0m : ∑ i, ((Ay_of A u).mulVec x0 i) * hm i = 0 := by
        have hz := hqy_m0 hm x0 hhm hx0
        rw [hqy_rot', Fin.sum_univ_succ] at hz
        simp_rw [hvt0, zero_mul, Finset.sum_const_zero, zero_mul, zero_add] at hz
        have ht_v : ∀ t : Fin 6, ∑ i, vt t.succ i * (hm + x0) i = ∑ i, vt t.succ i * x0 i := fun t => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hvt_m t hm hhm, zero_add]
        have ht_p : ∀ t : Fin 6, pform At t.succ (hm + x0) = 2 * ∑ i, ((At t.succ).mulVec x0 i) * hm i := fun t => by
          rw [add_comm]; change ∑ i, ∑ j, At t.succ i j * (x0 + hm) i * (x0 + hm) j = _
          rw [pform_add_symm (hAtT t.succ)]
          have h1 : ∑ i, ∑ j, At t.succ i j * x0 i * x0 j = 0 := hp_d0 t.succ (Fin.succ_ne_zero t) x0 hx0
          have h2 : ∑ i, ∑ j, At t.succ i j * hm i * hm j = 0 := hp_dm t.succ (Fin.succ_ne_zero t) hm hhm
          rw [h1, h2]; ring
        simp_rw [ht_v, ht_p] at hz
        have heq : ∑ i, ((Ay_of A u).mulVec x0 i) * hm i =
            ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * ∑ i, ((At t.succ).mulVec x0 i) * hm i := by
          rw [hAu]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun k _ => by ring
        have h2 : ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * (2 * ∑ i, ((At t.succ).mulVec x0 i) * hm i) =
            2 * ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * ∑ i, ((At t.succ).mulVec x0 i) * hm i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
        rw [h2] at hz; linarith
      have hpoly : ∀ r : ℝ,
          (qy (xp + x0) - ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * pform At t.succ (xp + x0)) +
          ((∑ i, gqy (xp + x0) i * hm i) - 2 * ∑ i, ((Ay_of A u).mulVec xp i) * hm i) * r +
          (3 * ∑ a, ∑ b, ∑ c, Qy a b c * hm a * hm b * (xp + x0) c) * r ^ 2 +
          qy hm * r ^ 3 = 0 := by
        intro r
        have hL : qy ((xp + x0) + r • hm) = qy (xp + x0) + r * (∑ i, gqy (xp + x0) i * hm i) +
            r ^ 2 * (3 * ∑ a, ∑ b, ∑ c, Qy a b c * hm a * hm b * (xp + x0) c) + r ^ 3 * qy hm := by
          rw [hQy_q, symm3_add_smul (S := Qy)
            (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ1])
            (fun a b c => Finset.sum_congr rfl fun s _ => by rw [hQ2]),
            ← hQy_q, ← hQy_q]
          have hg := congrArg (r * ·) (hQy_g (xp + x0) hm); linarith
        have hR : qy ((xp + x0) + r • hm) =
            (∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * pform At t.succ (xp + x0)) +
            2 * r * ∑ i, ((Ay_of A u).mulVec xp i) * hm i := by
          change ∑ a, y a * qform Q a _ = _
          rw [hqy_rot', Fin.sum_univ_succ]
          simp_rw [hvt0, zero_mul, Finset.sum_const_zero, zero_mul, zero_add]
          have ht_v : ∀ t : Fin 6, ∑ i, vt t.succ i * ((xp + x0) + r • hm) i = ∑ i, vt t.succ i * x0 i := fun t => by
            rw [hvt_proj t ((xp + x0) + r • hm)]
            have hp0 : sp.P0.mulVec ((xp + x0) + r • hm) = x0 := by
              rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, ← hxp, ← hhm,
                Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sp.hP0p, sp.hP0m, hx0]
              simp only [Matrix.zero_mulVec, smul_zero, zero_add, add_zero]
            rw [hp0]
          have ht_p : ∀ t : Fin 6, pform At t.succ ((xp + x0) + r • hm) =
              pform At t.succ (xp + x0) + 2 * r * ∑ i, ((At t.succ).mulVec (xp + x0) i) * hm i := fun t => by
            change ∑ i, ∑ j, At t.succ i j * ((xp + x0) + r • hm) i * ((xp + x0) + r • hm) j = _
            rw [pform_add_symm (hAtT t.succ)]
            have h1 : ∑ i, ∑ j, At t.succ i j * (r • hm) i * (r • hm) j = 0 := by
              have hsc : ∑ i, ∑ j, At t.succ i j * (r • hm) i * (r • hm) j = r ^ 2 * pform At t.succ hm := by
                simp only [pform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
              rw [hsc, hp_dm t.succ (Fin.succ_ne_zero t) hm hhm, mul_zero]
            rw [h1, add_zero]; change pform At t.succ (xp + x0) + _ = _
            congr 1; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          simp_rw [ht_v, ht_p, mul_add, Finset.sum_add_distrib]
          congr 1
          have hsum_u : ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * (2 * r * ∑ i, ((At t.succ).mulVec (xp + x0) i) * hm i) =
              2 * r * ∑ i, ((Ay_of A u).mulVec (xp + x0) i) * hm i := by
            rw [hAu]; simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun k _ => by ring
          rw [hsum_u, Matrix.mulVec_add]
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hAu_x0m, add_zero]
        linarith
      linarith [(poly3_zero hpoly).2.1]
    have hdec : h = sp.Pp.mulVec h + sp.Pm.mulVec h + sp.P0.mulVec h := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
    conv_lhs => rw [hdec]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      hdir_p (sp.Pp.mulVec h) (by rw [Matrix.mulVec_mulVec, sp.hPp_sq]),
      hdir_0 (sp.P0.mulVec h) (by rw [Matrix.mulVec_mulVec, sp.hP0_sq]),
      hdir_m (sp.Pm.mulVec h) (by rw [Matrix.mulVec_mulVec, sp.hPm_sq]), zero_add, add_zero]
    congr 1; rw [← dot_mulVec_symm sp.hPmT ((Ay_of A u).mulVec xp) h]
  intro i; have h := hdir (Pi.single i 1)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)] at h
  simpa [gqy] using h

-- Step 7b: norm identity sum_t <vt t.succ, x0>^2 = |x0|^2
private lemma vt_norm_x0
    (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ)
    (Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ)
    (hAT : ∀ s, (A s).transpose = A s)
    (hAy3 : ∀ y : Fin 7 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (y : Fin 7 → ℝ) (hy : ∑ s, y s * y s = 1)
    (R : Matrix (Fin 7) (Fin 7) ℝ) (hRorth : R.transpose * R = 1) (hR0 : ∀ s, R s 0 = y s)
    (sp : SpecProj (Ay_of A y))
    (vt : Fin 7 → (Fin 24 → ℝ))
    (hOT42 : ∀ x : Fin 24 → ℝ,
      (∑ s, y s * pform A s x) ^ 2 +
      (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
      3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay_of A y * Ay_of A y) i j * x j)) -
      4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay_of A y i j * x j) ^ 2) +
      4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay_of A y i j * x j)) ^ 2) = 0)
    (x0 : Fin 24 → ℝ) (hx0 : sp.P0.mulVec x0 = x0)
    (hgqy_eq : ∀ xp : Fin 24 → ℝ, sp.Pp.mulVec xp = xp →
      ∀ i : Fin 24, (∑ a, y a * gqform Q a (xp + x0) i) =
        2 * sp.Pm.mulVec ((Ay_of A (fun s => ∑ t : Fin 6, (∑ j, vt t.succ j * x0 j) * R s t.succ)).mulVec xp) i) :
    ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) ^ 2 = ∑ i, x0 i * x0 i := by
  let At : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ := fun r => ∑ s, R s r • A s
  let A0 := Ay_of A y
  have hAt0 : At 0 = A0 := by
    simp only [At, A0, Ay_of]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  have hAtT : ∀ r, (At r).transpose = At r := fun r => by
    simp only [At, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hR_orth0 : ∀ t : Fin 7, t ≠ 0 → ∑ s, y s * R s t = 0 := by
    intro t ht
    have h := congrFun (congrFun hRorth 0) t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ht.symm, ite_false] at h
    rw [← h]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  have hp_dp : ∀ t : Fin 7, t ≠ 0 → ∀ xp, sp.Pp.mulVec xp = xp → pform At t xp = 0 := fun t ht xp hxp =>
    pform_diag_zero sp.hPpT (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.1 xp hxp
  have hp_d0 : ∀ t : Fin 7, t ≠ 0 → ∀ w0, sp.P0.mulVec w0 = w0 → pform At t w0 = 0 := fun t ht w0 hw0 =>
    pform_diag_zero sp.hP0T (polar_blocks A hAT hAy3 y hy sp (fun s => R s t) (hR_orth0 t ht)).1.2.2 w0 hw0
  set u : Fin 7 → ℝ := fun s => ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) * R s t.succ
  have huy : ∑ s, y s * u s = 0 := by
    simp only [u, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ => by
      have : ∑ s, y s * ((∑ i, vt t.succ i * x0 i) * R s t.succ) =
          (∑ i, vt t.succ i * x0 i) * ∑ s, y s * R s t.succ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hR_orth0 t.succ (Fin.succ_ne_zero t), mul_zero]
  have hunorm : ∑ s, u s * u s = ∑ t : Fin 6, (∑ i, vt t.succ i * x0 i) ^ 2 :=
    orth7_norm_tail hRorth (fun t => ∑ i, vt t.succ i * x0 i)
  have hdiff_id : ∀ xp : Fin 24 → ℝ, sp.Pp.mulVec xp = xp →
      2 * (∑ t : Fin 6, (∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2) -
      2 * (∑ i, sp.P0.mulVec ((Ay_of A u).mulVec xp) i ^ 2) =
      ((∑ i, x0 i * x0 i) - (∑ s, u s * u s)) * ∑ i, xp i * xp i := by
    intro xp hxp; set x := xp + x0
    have hOT := hOT42 x; rw [hy, mul_one] at hOT
    have hpt : ∀ t, pform At t x = ∑ s, R s t * pform A s x := fun t => by
      simp only [pform, At, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hrot1 : ∑ s : Fin 7, pform A s x ^ 2 = ∑ t : Fin 7, pform At t x ^ 2 := by
      simp_rw [sq, hpt, orth7_sum_cols hRorth]
    have hAt_mv : ∀ t i, (At t).mulVec x i = ∑ s, R s t * ∑ j, A s i j * x j := fun t i => by
      simp only [At, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
    have hrot_dot : ∀ (w : Fin 24 → ℝ) (t : Fin 7),
        ∑ i, ((At t).mulVec x i) * w i = ∑ s, R s t * (∑ i, (∑ j, A s i j * x j) * w i) := fun w t => by
      simp_rw [hAt_mv]
      conv_lhs => arg 2; ext i; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrot2 : ∑ s : Fin 7, pform A s x * (∑ i, (∑ j, A s i j * x j) * (∑ j, (A0 * A0) i j * x j)) =
        ∑ t : Fin 7, pform At t x * (∑ i, ((At t).mulVec x i) * ((A0 * A0).mulVec x i)) := by
      have hdt : ∀ t, ∑ i, ((At t).mulVec x i) * ((A0 * A0).mulVec x i) =
          ∑ s, R s t * (∑ i, (∑ j, A s i j * x j) * (∑ j, (A0 * A0) i j * x j)) :=
        fun t => hrot_dot ((A0 * A0).mulVec x) t
      simp_rw [hpt, hdt, orth7_sum_cols hRorth]
    have hrot3 : ∑ s : Fin 7, (∑ i, (∑ j, A s i j * x j) * (∑ j, A0 i j * x j)) ^ 2 =
        ∑ t : Fin 7, (∑ i, ((At t).mulVec x i) * (A0.mulVec x i)) ^ 2 := by
      have hdt : ∀ t, ∑ i, ((At t).mulVec x i) * (A0.mulVec x i) =
          ∑ s, R s t * (∑ i, (∑ j, A s i j * x j) * (∑ j, A0 i j * x j)) :=
        fun t => hrot_dot (A0.mulVec x) t
      simp_rw [sq, hdt, orth7_sum_cols hRorth]
    have hpy_eq : ∑ s, y s * pform A s x = pform At 0 x := by
      rw [hpt 0]; exact Finset.sum_congr rfl fun s _ => by rw [hR0 s]
    rw [hpy_eq, hrot1, hrot2, hrot3] at hOT
    have hA0x : A0.mulVec x = xp := by
      rw [Matrix.mulVec_add, ← hxp, ← hx0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        sp.hA0Pp, sp.hA0P0, Matrix.zero_mulVec, add_zero, hxp]
    have hA02x : (A0 * A0).mulVec x = xp := by
      rw [← Matrix.mulVec_mulVec, hA0x, ← hxp, Matrix.mulVec_mulVec, sp.hA0Pp, hxp]
    have hxp_x0 : ∑ i, xp i * x0 i = 0 := by
      rw [← hxp, ← hx0, dot_mulVec_symm sp.hPpT xp, Matrix.mulVec_mulVec, sp.hPp0, Matrix.zero_mulVec]; simp
    have hnx : ∑ i, x i * x i = (∑ i, xp i * xp i) + ∑ i, x0 i * x0 i := by
      have hex : ∑ i, (xp i + x0 i) * (xp i + x0 i) =
          (∑ i, xp i * xp i) + 2 * (∑ i, xp i * x0 i) + ∑ i, x0 i * x0 i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      simpa only [x, Pi.add_apply, hex, hxp_x0] using by ring
    have hp0_val : pform At 0 x = ∑ i, xp i * xp i := by
      have h1 : pform At 0 x = ∑ i, x i * A0.mulVec x i := by
        simp only [pform, hAt0, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hA0x]; simp only [x, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h2 : ∑ i, x0 i * xp i = 0 := by rw [← hxp_x0]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2, add_zero]
    have hpt_val : ∀ t : Fin 6, pform At t.succ x = 2 * ∑ i, ((At t.succ).mulVec x0 i) * xp i := fun t => by
      rw [show x = x0 + xp from add_comm xp x0]
      change ∑ i, ∑ j, At t.succ i j * (x0 + xp) i * (x0 + xp) j = _
      rw [pform_add_symm (hAtT t.succ)]
      have h1 : ∑ i, ∑ j, At t.succ i j * x0 i * x0 j = 0 := hp_d0 t.succ (Fin.succ_ne_zero t) x0 hx0
      have h2 : ∑ i, ∑ j, At t.succ i j * xp i * xp j = 0 := hp_dp t.succ (Fin.succ_ne_zero t) xp hxp
      rw [h1, h2]; ring
    have hdot_t : ∀ t : Fin 6, ∑ i, ((At t.succ).mulVec x i) * xp i = ∑ i, ((At t.succ).mulVec x0 i) * xp i := fun t => by
      have hpp0 : ∑ i, ((At t.succ).mulVec xp i) * xp i = 0 := by
        have := hp_dp t.succ (Fin.succ_ne_zero t) xp hxp
        have h1 : ∑ i, ((At t.succ).mulVec xp i) * xp i = pform At t.succ xp := by
          simp only [pform, Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        linarith
      simp only [x, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, hpp0, zero_add]
    have hA0x_norm : ∑ i, (∑ j, A0 i j * x j) ^ 2 = ∑ i, xp i * xp i := by
      change ∑ i, (A0.mulVec x i) ^ 2 = _; rw [hA0x]; refine Finset.sum_congr rfl fun i _ => sq (xp i)
    have hgq_norm : ∑ i, (∑ a, y a * gqform Q a x i) ^ 2 = 4 * ∑ i, sp.Pm.mulVec ((Ay_of A u).mulVec xp) i ^ 2 := by
      dsimp only [x]; simp_rw [hgqy_eq xp hxp, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hA0x, hA02x, hnx, hp0_val, hA0x_norm, hgq_norm] at hOT
    rw [Fin.sum_univ_succ (f := fun t => pform At t x ^ 2),
      Fin.sum_univ_succ (f := fun t => pform At t x * ∑ i, (At t).mulVec x i * xp i),
      Fin.sum_univ_succ (f := fun t => (∑ i, (At t).mulVec x i * xp i) ^ 2)] at hOT
    rw [hp0_val] at hOT
    have hAt0_dot : ∑ i, ((At 0).mulVec x i) * xp i = ∑ i, xp i * xp i := by
      rw [hAt0, hA0x]
    rw [hAt0_dot] at hOT
    simp_rw [hpt_val, hdot_t] at hOT
    have hs1 : ∑ t : Fin 6, (2 * ∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 =
        4 * ∑ t : Fin 6, (∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    have hs2 : ∑ t : Fin 6, (2 * ∑ i, ((At t.succ).mulVec x0 i) * xp i) * (∑ i, ((At t.succ).mulVec x0 i) * xp i) =
        2 * ∑ t : Fin 6, (∑ i, ((At t.succ).mulVec x0 i) * xp i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hs1, hs2] at hOT
    have hn := (polar_blocks A hAT hAy3 y hy sp u huy).2.1 xp hxp
    linarith
  have hle : ∑ i, x0 i * x0 i ≤ ∑ s, u s * u s := by
    let L1 : LinearMap.range sp.Pp.toLin' →ₗ[ℝ] (Fin 6 → ℝ) :=
      { toFun := fun w t => ∑ i, ((At t.succ).mulVec x0 i) * w.1 i
        map_add' := fun w1 w2 => by ext t; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r w => by ext t; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    have hlt : Module.finrank ℝ (Fin 6 → ℝ) < Module.finrank ℝ (LinearMap.range sp.Pp.toLin') := by
      rw [sp.hdimPp, Module.finrank_fin_fun]; norm_num
    obtain ⟨w, hwne, hLw⟩ := exists_nonzero_ker_of_finrank_lt L1 hlt
    have hwp : sp.Pp.mulVec w.1 = w.1 := by
      obtain ⟨z', hz'⟩ := w.2; rw [← hz']; change sp.Pp.mulVec (sp.Pp.mulVec z') = sp.Pp.mulVec z'
      rw [Matrix.mulVec_mulVec, sp.hPp_sq]
    have hwpos := vec_pos_of_ne_zero (fun h0 => hwne (Subtype.ext h0))
    have hd := hdiff_id w.1 hwp
    have hz1 : ∀ t : Fin 6, ∑ i, ((At t.succ).mulVec x0 i) * w.1 i = 0 := fun t => congrFun hLw t
    simp_rw [hz1, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, zero_sub] at hd
    have hnn : 0 ≤ ∑ i, sp.P0.mulVec ((Ay_of A u).mulVec w.1) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hge : ∑ s, u s * u s ≤ ∑ i, x0 i * x0 i := by
    let L2 : LinearMap.range sp.Pp.toLin' →ₗ[ℝ] LinearMap.range sp.P0.toLin' :=
      { toFun := fun w => ⟨sp.P0.mulVec ((Ay_of A u).mulVec w.1), ⟨(Ay_of A u).mulVec w.1, rfl⟩⟩
        map_add' := fun w1 w2 => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun r w => by ext i; simp [Matrix.mulVec_smul] }
    have hlt : Module.finrank ℝ (LinearMap.range sp.P0.toLin') < Module.finrank ℝ (LinearMap.range sp.Pp.toLin') := by
      rw [sp.hdimP0, sp.hdimPp]; norm_num
    obtain ⟨w, hwne, hLw⟩ := exists_nonzero_ker_of_finrank_lt L2 hlt
    have hwp : sp.Pp.mulVec w.1 = w.1 := by
      obtain ⟨z', hz'⟩ := w.2; rw [← hz']; change sp.Pp.mulVec (sp.Pp.mulVec z') = sp.Pp.mulVec z'
      rw [Matrix.mulVec_mulVec, sp.hPp_sq]
    have hwpos := vec_pos_of_ne_zero (fun h0 => hwne (Subtype.ext h0))
    have hd := hdiff_id w.1 hwp
    have hz2 : sp.P0.mulVec ((Ay_of A u).mulVec w.1) = 0 := congrArg Subtype.val hLw
    rw [hz2] at hd; simp only [Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero, sub_zero] at hd
    have hnn : 0 ≤ ∑ t : Fin 6, (∑ i, ((At t.succ).mulVec x0 i) * w.1 i) ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    nlinarith
  linarith [hunorm]

private lemma unit_y_core
    (A : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ)
    (Q : Fin 7 → Fin 24 → Fin 24 → Fin 24 → ℝ)
    (v : Fin 7 → Fin 7 → (Fin 24 → ℝ))
    (hAT : ∀ s, (A s).transpose = A s)
    (hQ1 : ∀ a i j k, Q a i j k = Q a j i k)
    (hQ2 : ∀ a i j k, Q a i j k = Q a i k j)
    (hAy3 : ∀ y : Fin 7 → ℝ, Ay_of A y * Ay_of A y * Ay_of A y = (∑ s, y s * y s) • Ay_of A y)
    (hATr : ∀ s : Fin 7, (A s).trace = 0)
    (hAy2Tr : ∀ y : Fin 7 → ℝ, (Ay_of A y * Ay_of A y).trace = 18 * ∑ s, y s * y s)
    (hOT2 : ∀ (y : Fin 7 → ℝ) (x : Fin 24 → ℝ),
      ∑ i, (∑ j, Ay_of A y i j * x j) * (∑ a, y a * gqform Q a x i) = 0)
    (hOT5 : ∀ (y : Fin 7 → ℝ) (x : Fin 24 → ℝ),
      ∑ i, (∑ j, (Ay_of A y * Ay_of A y) i j * x j) * (∑ a, y a * gqform Q a x i) =
        2 * (∑ s, y s * y s) * ∑ a, y a * qform Q a x)
    (hOT42 : ∀ (y : Fin 7 → ℝ) (x : Fin 24 → ℝ),
      (∑ s, y s * pform A s x) ^ 2 +
      (∑ i, (∑ a, y a * gqform Q a x i) ^ 2) +
      3 * (∑ s, y s * y s) * (∑ s, pform A s x ^ 2) -
      4 * (∑ s, pform A s x * ∑ i, (∑ j, A s i j * x j) * (∑ j, (Ay_of A y * Ay_of A y) i j * x j)) -
      4 * (∑ i, x i * x i) * (∑ i, (∑ j, Ay_of A y i j * x j) ^ 2) +
      4 * (∑ s, (∑ i, (∑ j, A s i j * x j) * (∑ j, Ay_of A y i j * x j)) ^ 2) = 0)
    (hv : ∀ (a : Fin 7) (x : Fin 24 → ℝ), qform Q a x = ∑ s, (∑ i, v a s i * x i) * pform A s x)
    (y : Fin 7 → ℝ) (hy : ∑ s, y s * y s = 1) :
    (∀ i : Fin 24, ∑ a, ∑ s, y a * y s * v a s i = 0) ∧
    (∀ x : Fin 24 → ℝ,
      (∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2) +
      (∑ s, (∑ a, y a * ∑ i, v a s i * x i) ^ 2) = ∑ i, x i * x i) := by
  obtain ⟨R, hRorth, hR0⟩ := exists_orth7_sending_e0 hy
  let At : Fin 7 → Matrix (Fin 24) (Fin 24) ℝ := fun r => ∑ s, R s r • A s
  let vt : Fin 7 → (Fin 24 → ℝ) := fun t i => ∑ a, ∑ s, y a * R s t * v a s i
  set A0 := Ay_of A y
  have hA0T : A0.transpose = A0 := by
    simp only [A0, Ay_of, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun s _ => by rw [hAT s]
  have hA03 : A0 * A0 * A0 = A0 := by have h := hAy3 y; rw [hy, one_smul] at h; exact h
  have hA0Tr : A0.trace = 0 := by
    simp only [A0, Ay_of, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [Matrix.trace_smul, hATr s, smul_zero]
  have hA02Tr : (A0 * A0).trace = 18 := by have h := hAy2Tr y; rw [hy, mul_one] at h; exact h
  let sp := mkSpecProj hA0T hA03 hA0Tr hA02Tr
  have hqy_rot : ∀ x : Fin 24 → ℝ, ∑ a, y a * qform Q a x = ∑ t : Fin 7, (∑ i, vt t i * x i) * pform At t x := by
    intro x
    have hpt : ∀ t, pform At t x = ∑ s, R s t * pform A s x := fun t => by
      simp only [pform, At, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hvt : ∀ t, ∑ i, vt t i * x i = ∑ s, R s t * (∑ a, y a * ∑ i, v a s i * x i) := fun t => by
      simp only [vt, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hvt, hpt, orth7_sum_cols hRorth]
    simp only [hv, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨hqy_p0, hqy_m0, hqy_pm⟩ := qy_vanish A Q y hy sp (hOT2 y) (hOT5 y)
  obtain ⟨hvt0, hvt_p, hvt_m⟩ := vt_vanish_0pm A hAT hAy3 y hy R hRorth hR0 sp vt
    (fun x => ∑ a, y a * qform Q a x) hqy_rot hqy_p0 hqy_m0 hqy_pm
  refine ⟨fun i => ?_, fun x => ?_⟩
  · have h := hvt0 i; simp only [vt] at h
    rw [← h]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by rw [hR0 s]
  · have hvt_proj : ∀ (t : Fin 6), ∑ i, vt t.succ i * x i = ∑ i, vt t.succ i * sp.P0.mulVec x i := by
      intro t
      have hdec : x = sp.Pp.mulVec x + sp.Pm.mulVec x + sp.P0.mulVec x := by
        rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, sp.hPsum, Matrix.one_mulVec]
      conv_lhs => rw [hdec]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
        hvt_p t (sp.Pp.mulVec x) (by rw [Matrix.mulVec_mulVec, sp.hPp_sq]),
        hvt_m t (sp.Pm.mulVec x) (by rw [Matrix.mulVec_mulVec, sp.hPm_sq]), zero_add]
    have h1 : ∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2 = ∑ i, x i * (A0 * A0).mulVec x i := by
      have ha : ∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2 = ∑ i, (A0.mulVec x i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
        simp only [A0, Ay_of, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by ring
      rw [ha]; simp_rw [sq]; rw [dot_mulVec_symm hA0T x (A0.mulVec x), Matrix.mulVec_mulVec]
    have h2 : ∑ s, (∑ a, y a * ∑ i, v a s i * x i) ^ 2 = ∑ i, x i * sp.P0.mulVec x i := by
      have hvt_s : ∀ t : Fin 7, ∑ i, vt t i * x i = ∑ s, R s t * (∑ a, y a * ∑ i, v a s i * x i) := fun t => by
        simp only [vt, Finset.sum_mul, Finset.mul_sum]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      have hrot : ∑ s, (∑ a, y a * ∑ i, v a s i * x i) ^ 2 = ∑ t : Fin 7, (∑ i, vt t i * x i) ^ 2 := by
        simp_rw [sq, hvt_s, orth7_sum_cols hRorth]
      rw [hrot, Fin.sum_univ_succ]; simp_rw [hvt0, zero_mul, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      have hpr : ∑ t : Fin 6, (∑ i, vt t.succ i * x i) ^ 2 = ∑ t : Fin 6, (∑ i, vt t.succ i * sp.P0.mulVec x i) ^ 2 :=
        Finset.sum_congr rfl fun t _ => by rw [hvt_proj t]
      rw [hpr]
      have hx0 : sp.P0.mulVec (sp.P0.mulVec x) = sp.P0.mulVec x := by rw [Matrix.mulVec_mulVec, sp.hP0_sq]
      have hnorm := vt_norm_x0 A Q hAT hAy3 y hy R hRorth hR0 sp vt (hOT42 y) (sp.P0.mulVec x) hx0
        (gqy_at_p0 A Q hAT hQ1 hQ2 hAy3 y hy R hRorth hR0 sp vt hqy_rot hqy_p0 hqy_m0 hvt0 hvt_p hvt_m (sp.P0.mulVec x) hx0)
      rw [hnorm, dot_idemp_sq sp.hP0T sp.hP0_sq x]
    rw [h1, h2]
    have hsum : (∑ i, x i * (A0 * A0).mulVec x i) + (∑ i, x i * sp.P0.mulVec x i) =
        ∑ i, x i * (A0 * A0 + sp.P0).mulVec x i := by
      simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have h1mat : A0 * A0 + sp.P0 = 1 := by
      have := sp.hPsum; rw [← sp.hA02_eq] at this; exact this
    rw [hsum, h1mat, Matrix.one_mulVec]

end CoreAlgebra

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro T A Q s1 s2 s3 hG hL h0000 h00ij hA hQ hv
  obtain ⟨v, hv⟩ := hv
  have h000i : ∀ i : Fin 31, T 0 0 0 i.succ = 0 := T_000i_zero s1 s2 s3 hG h0000
  have hA' : ∀ s i j, A s i j = 3 / 2 * T 0 (idxY s).succ (idxX i).succ (idxX j).succ := by
    intro s i j; rw [idxY_succ, idxX_succ, idxX_succ]; exact hA s i j
  have hQ' : ∀ s i j k, Q s i j k = 1 / 2 * T (idxY s).succ (idxX i).succ (idxX j).succ (idxX k).succ := by
    intro s i j k; rw [idxY_succ, idxX_succ, idxX_succ, idxX_succ]; exact hQ s i j k
  have hAT : ∀ s, (A s).transpose = A s := fun s => by
    ext i j; simp only [Matrix.transpose_apply, hA' s j i, hA' s i j, s3]
  have hQ1 : ∀ a i j k, Q a i j k = Q a j i k := fun a i j k => by rw [hQ', hQ', s2]
  have hQ2 : ∀ a i j k, Q a i j k = Q a i k j := fun a i j k => by rw [hQ', hQ', s3]
  obtain ⟨hPDE3, hPDE2, hPDE1, hPDE0⟩ := ot_t_pdes s1 s2 s3 hG h0000 h000i h00ij
  obtain ⟨hf3_eq, hgf3_x, hgf3_y, hf3_03⟩ := ot_f3_eq s2 s3 hA' hPDE3
  have hATr : ∀ s : Fin 7, (A s).trace = 0 := ot_tr_A s1 s2 s3 hL h000i hA' hf3_03
  have hf4_all := ot_f4_vals s1 s2 s3 hPDE2 hgf3_x hgf3_y
  have hgf4 := ot_gf4_comps s1 s2 s3 hAT hQ' (fun x => (hf4_all x 0).1) (fun x y => (hf4_all x y).2.1)
    (fun x y => (hf4_all x y).2.2.1) (fun y => (hf4_all 0 y).2.2.2)
  have hAy2Tr : ∀ y : Fin 7 → ℝ, (Ay_of A y * Ay_of A y).trace = 18 * ∑ s, y s * y s :=
    ot_tr_Ay2 s1 s2 s3 hAT hL h00ij (fun x y => (hf4_all x y).2.1) (fun y => (hf4_all 0 y).2.2.2)
  have hPDE := ot_from_PDE1_PDE0 hAT hPDE1 hPDE0 hf3_eq hgf3_x hgf3_y hgf4
  have hunit := unit_y_core A Q v hAT hQ1 hQ2 (fun y => (hPDE y).1) hATr hAy2Tr
    (fun y => (hPDE y).2.1) (fun y => (hPDE y).2.2.1) (fun y => (hPDE y).2.2.2) hv
  -- Extend unit-vector results to all y in Fin 7 -> R
  have hquad0 : ∀ (y : Fin 7 → ℝ) (i : Fin 24), ∑ a, ∑ s, y a * y s * v a s i = 0 := by
    intro y i
    by_cases hy0 : ∑ s, y s * y s = 0
    · have hy : ∀ s, y s = 0 := fun s => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 hy0 s (Finset.mem_univ s))
      simp [hy]
    · have hypos : 0 < ∑ s, y s * y s :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) (Ne.symm hy0)
      set r := Real.sqrt (∑ s, y s * y s)
      have hr2 : r ^ 2 = ∑ s, y s * y s := Real.sq_sqrt hypos.le
      have hu : ∑ s, (r⁻¹ • y) s * (r⁻¹ • y) s = 1 := by
        have : ∑ s, (r⁻¹ * y s) * (r⁻¹ * y s) = (r ^ 2)⁻¹ * ∑ s, y s * y s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simpa only [Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hypos.ne']
      have h := (hunit (r⁻¹ • y) hu).1 i
      have hsc : ∑ a, ∑ s, (r⁻¹ • y) a * (r⁻¹ • y) s * v a s i =
          (r ^ 2)⁻¹ * ∑ a, ∑ s, y a * y s * v a s i := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hsc, hr2] at h
      have hne : (∑ s, y s * y s)⁻¹ ≠ 0 := inv_ne_zero hypos.ne'
      exact (mul_eq_zero.1 h).resolve_left hne
  refine ⟨v, ?_, hv, ?_⟩
  · intro a s; funext i; simp only [Pi.neg_apply]
    have h1 := hquad0 (Pi.single a 1) i
    have h2 := hquad0 (Pi.single s 1) i
    have h12 := hquad0 (Pi.single a 1 + Pi.single s 1) i
    have hsing : ∀ (u w : Fin 7), ∑ p, ∑ q, (Pi.single u (1 : ℝ) : Fin 7 → ℝ) p *
        (Pi.single w (1 : ℝ) : Fin 7 → ℝ) q * v p q i = v u w i := fun u w => by
      rw [Finset.sum_eq_single u (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
      rw [Finset.sum_eq_single w (fun q _ hq => by simp [Pi.single_eq_of_ne hq]) (by simp)]; simp
    rw [hsing a a] at h1; rw [hsing s s] at h2
    have hex : ∑ p, ∑ q, ((Pi.single a (1 : ℝ) : Fin 7 → ℝ) p + (Pi.single s (1 : ℝ) : Fin 7 → ℝ) p) *
        ((Pi.single a (1 : ℝ) : Fin 7 → ℝ) q + (Pi.single s (1 : ℝ) : Fin 7 → ℝ) q) * v p q i =
        (∑ p, ∑ q, (Pi.single a (1 : ℝ) : Fin 7 → ℝ) p * (Pi.single a (1 : ℝ) : Fin 7 → ℝ) q * v p q i) +
        (∑ p, ∑ q, (Pi.single a (1 : ℝ) : Fin 7 → ℝ) p * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) q * v p q i) +
        (∑ p, ∑ q, (Pi.single s (1 : ℝ) : Fin 7 → ℝ) p * (Pi.single a (1 : ℝ) : Fin 7 → ℝ) q * v p q i) +
        (∑ p, ∑ q, (Pi.single s (1 : ℝ) : Fin 7 → ℝ) p * (Pi.single s (1 : ℝ) : Fin 7 → ℝ) q * v p q i) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simp only [Pi.add_apply] at h12
    rw [hex, hsing a a, hsing a s, hsing s a, hsing s s] at h12
    linarith
  · intro y x
    by_cases hy0 : ∑ s, y s * y s = 0
    · have hy : ∀ s, y s = 0 := fun s => mul_self_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).1 hy0 s (Finset.mem_univ s))
      simp [hy]
    · have hypos : 0 < ∑ s, y s * y s :=
        lt_of_le_of_ne (Finset.sum_nonneg fun s _ => mul_self_nonneg _) (Ne.symm hy0)
      set r := Real.sqrt (∑ s, y s * y s)
      have hr2 : r ^ 2 = ∑ s, y s * y s := Real.sq_sqrt hypos.le
      have hu : ∑ s, (r⁻¹ • y) s * (r⁻¹ • y) s = 1 := by
        have : ∑ s, (r⁻¹ * y s) * (r⁻¹ * y s) = (r ^ 2)⁻¹ * ∑ s, y s * y s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simpa only [Pi.smul_apply, smul_eq_mul, this, hr2, inv_mul_cancel₀ hypos.ne']
      have h := (hunit (r⁻¹ • y) hu).2 x
      have h1 : ∑ i, (∑ s, (r⁻¹ • y) s * ∑ j, A s i j * x j) ^ 2 =
          (r ^ 2)⁻¹ * ∑ i, (∑ s, y s * ∑ j, A s i j * x j) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have : ∑ s, (r⁻¹ • y) s * ∑ j, A s i j * x j = r⁻¹ * ∑ s, y s * ∑ j, A s i j * x j := by
          simp only [Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [this]; ring
      have h2 : ∑ s, (∑ a, (r⁻¹ • y) a * ∑ i, v a s i * x i) ^ 2 =
          (r ^ 2)⁻¹ * ∑ s, (∑ a, y a * ∑ i, v a s i * x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        have : ∑ a, (r⁻¹ • y) a * ∑ i, v a s i * x i = r⁻¹ * ∑ a, y a * ∑ i, v a s i * x i := by
          simp only [Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [this]; ring
      rw [h1, h2, ← mul_add, hr2] at h
      have hmul := congrArg (fun z => (∑ s, y s * y s) * z) h
      rw [← mul_assoc, mul_inv_cancel₀ hypos.ne', one_mul] at hmul
      exact hmul
