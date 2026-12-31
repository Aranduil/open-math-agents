import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Reindex each cofactor sum by a transposition of either its rows or its columns.
open Finset Equiv

private theorem average {I Q : Type} [Fintype I] [Fintype Q]
    (w : I → ℕ) (L : I → Q → ℕ) (e : I → Perm Q) (W : Q → ℕ)
    (gap : (∑ a, w a * ∑ q, L a q) < ∑ q, W q) :
    ∃ p, (∑ a, w a * L a (e a p)) < W p := by
  have E : (∑ p, ∑ a, w a * L a (e a p)) = ∑ a, w a * ∑ q, L a q := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [← mul_sum, Equiv.sum_comp (e a) (L a)]
  rw [← E] at gap
  obtain ⟨p, _, hp⟩ := exists_lt_of_sum_lt gap
  exact ⟨p, hp⟩

private theorem price {I : Type} [Fintype I] (A : Finset I)
    (m a g : I → ℕ) (W : ℕ) (hm : ∀ b ∈ A, 0 < m b)
    (hg : ∀ b ∈ A, a b * W = g b * m b) (hs : ∑ b, g b < W) :
    (∑ b ∈ A, (a b : ℚ) / m b) < 1 := by
  have hW : (0 : ℚ) < W := by exact_mod_cast (show 0 < W by omega)
  apply (mul_lt_mul_iff_left₀ hW).mp
  rw [one_mul, sum_mul]
  calc
    _ = ∑ b ∈ A, (g b : ℚ) := by
      refine sum_congr rfl fun b hb => ?_
      have h : (0 : ℚ) < m b := by exact_mod_cast hm b hb
      rw [div_mul_eq_mul_div, div_eq_iff h.ne']
      exact_mod_cast hg b hb
    _ < _ := by
      have l : ∑ b ∈ A, g b < W :=
        lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ A)) hs
      exact_mod_cast l

theorem OMA.solution : OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H1_R2_H2_R1.H1 := by
  intro n D x v h i r c F A ok rowCost colCost z t zx zv
  let L (w u : Fin n) (p : Perm (Fin n)) :=
    if p x = h ∧ p w = u ∧ p v = i then ∏ b ∈ A w, D (p b) b else 0
  have supported (p : Perm (Fin n)) (pos : 0 < L z t p) : ok z t p := by
    unfold L at pos
    split at pos
    next pins =>
      refine ⟨pins.1, pins.2.1, pins.2.2, ?_⟩
      intro b hb
      exact Nat.pos_of_ne_zero ((prod_ne_zero_iff.mp pos.ne') b hb)
    next => omega
  have factor (p : Perm (Fin n)) (s : ok z t p) (b : Fin n) (hb : b ∈ A z) :
      L z t p = D (p b) b * (∏ k ∈ (A z).erase b, D (p k) k) := by
    unfold L
    rw [if_pos ⟨s.1, s.2.1, s.2.2.1⟩, mul_prod_erase _ (fun k => D (p k) k) hb]
  constructor
  · intro gap
    let e := fun a => Equiv.mulLeft (swap t a : Perm (Fin n))
    obtain ⟨p, hp⟩ := average r (L z) e (L z t) gap
    have s := supported p (Nat.zero_lt_of_lt hp)
    let g (a : Fin n) := r a * L z a (e a p)
    have small : ∑ b, g (p b) < L z t p := by rw [Equiv.sum_comp p g]; exact hp
    refine ⟨p, s, price (A z) (fun b => D (p b) b) (fun b => r (p b) * D t b)
      (fun b => g (p b)) (L z t p) s.2.2.2 ?_ small⟩
    intro b hb
    obtain ⟨bv, bz, bx⟩ : b ≠ v ∧ b ≠ z ∧ b ≠ x := by simpa [A] using hb
    let q := e (p b) p
    have action (k : Fin n) : q k = swap t (p b) (p k) := rfl
    have fixed (k : Fin n) (kz : k ≠ z) (kb : k ≠ b) : q k = p k := by
      rw [action, swap_apply_of_ne_of_ne _ (p.injective.ne kb)]
      rw [← s.2.1]
      exact p.injective.ne kz
    have val : L z (p b) q = D t b * ∏ k ∈ (A z).erase b, D (p k) k := by
      have pins : q x = h ∧ q z = p b ∧ q v = i :=
        ⟨(fixed x zx.symm bx.symm).trans s.1, by rw [action, s.2.1, swap_apply_left],
          (fixed v zv.symm bv.symm).trans s.2.2.1⟩
      unfold L
      rw [if_pos pins, ← mul_prod_erase _ (fun k => D (q k) k) hb,
        action b, swap_apply_right]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      obtain ⟨kb, inA⟩ := mem_erase.mp hk
      rw [fixed k (mem_erase.mp (mem_erase.mp inA).2).1 kb]
    change r (p b) * D t b * L z t p = r (p b) * L z (p b) q * D (p b) b
    rw [factor p s b hb, val]
    ring
  · intro gap
    let e := fun b => Equiv.mulRight (swap z b : Perm (Fin n))
    obtain ⟨p, hp⟩ := average c (fun b => L b t) e (L z t) gap
    have s := supported p (Nat.zero_lt_of_lt hp)
    refine ⟨p, s, price (A z) (fun b => D (p b) b) (fun b => c b * D (p b) z)
      (fun b => c b * L b t (e b p)) (L z t p) s.2.2.2 ?_ hp⟩
    intro b hb
    obtain ⟨bv, bz, bx⟩ : b ≠ v ∧ b ≠ z ∧ b ≠ x := by simpa [A] using hb
    let q := e b p
    have action (k : Fin n) : q k = p (swap z b k) := rfl
    have fixed (k : Fin n) (kz : k ≠ z) (kb : k ≠ b) : q k = p k := by
      rw [action, swap_apply_of_ne_of_ne kz kb]
    have val : L b t q = D (p b) z * ∏ k ∈ (A z).erase b, D (p k) k := by
      have pins : q x = h ∧ q b = t ∧ q v = i :=
        ⟨(fixed x zx.symm bx.symm).trans s.1, by rw [action, swap_apply_right, s.2.1],
          (fixed v zv.symm bv.symm).trans s.2.2.1⟩
      have hz : z ∈ A b := by simp [A, zv, zx, bz.symm]
      have rest : (A b).erase z = (A z).erase b := by
        ext k
        simp only [A, mem_erase]
        tauto
      unfold L
      rw [if_pos pins, ← mul_prod_erase _ (fun k => D (q k) k) hz,
        action z, swap_apply_left, rest]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      obtain ⟨kb, inA⟩ := mem_erase.mp hk
      rw [fixed k (mem_erase.mp (mem_erase.mp inA).2).1 kb]
    change c b * D (p b) z * L z t p = c b * L b t q * D (p b) b
    rw [factor p s b hb, val]
    ring
