import OMAReductions.R_self_orthogonal_mds_codes_length_q_plus_one_R2
import Mathlib

/-!
Proof of `OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2.H1`:
for every odd prime power `q = p^m >= 25` (`m >= 2`), no Euclidean self-orthogonal
code of length `q + 1` over `GaloisField p m` contains the `(q - 1) / 2` generator
rows of an extended Generalized Reed-Solomon code with nonzero column multipliers.

Proof outline:
1. Self-orthogonality of the rows gives `sum_i v_i^2 a_i^s = 0` for `s <= q - 4`,
   and `-v_inf^2` for `s = q - 3`.
2. Expanding `sum_i v_i^2 (a_i - a_j)^(q - 1)` shows `v_j^2` is a quadratic in `a_j`
   with leading coefficient `v_inf^2`.
3. Completing the square gives `gamma` such that every `y` has a nonzero `u`
   with `u^2 = y^2 + gamma`.
4. Then `y -> u - y` is an injective self-map of the field that never vanishes.
-/

private lemma hyperbola_contradiction {F : Type} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (γ : F)
    (hu : ∀ x : F, ∃ u : F, u ≠ 0 ∧ u ^ 2 = x ^ 2 + γ) : False := by
  choose u hu_ne hu using hu
  have hγ : γ ≠ 0 := fun h => hu_ne 0 (by simpa [h] using hu 0)
  have key : ∀ x, u x - x ≠ 0 := fun x h => hγ (by linear_combination (u x + x) * h - hu x)
  have inj : Function.Injective fun x => u x - x := fun x y h =>
    mul_left_cancel₀ (mul_ne_zero h2 (key x)) (by
      dsimp only at h
      linear_combination hu x - hu y - (u y + y + u x - x) * h)
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 inj 0
  exact key x hx

open Finset in
theorem OMA.solution : OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2.H1 := by
  intro p m hp hp2 hm hq a v hv ⟨C, horth, hmem⟩
  have := Fintype.ofEquiv _ a
  have h2 : (2 : GaloisField p m) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq (GaloisField p m) p])
  have : NeZero (2 : GaloisField p m) := ⟨h2⟩
  obtain ⟨n, hn⟩ : ∃ n, p ^ m = n + 3 := ⟨p ^ m - 3, by omega⟩
  have hcard : Fintype.card (GaloisField p m) = n + 3 := by simp [← Fintype.card_congr a, hn]
  have hodd := Nat.odd_iff.1 ((hp.out.odd_of_ne_two hp2).pow (n := m))
  set w := v (Fin.last _) with hw
  have hM : ∀ s ≤ n, ∑ i, v (Fin.castSucc i) ^ 2 * a i ^ s = -if s = n then w ^ 2 else 0 := by
    intro s hs
    have h0 := horth _ (hmem ⟨s / 2, by omega⟩) _ (hmem ⟨s - s / 2, by omega⟩)
    simp [Fin.sum_univ_castSucc, ← hw] at h0
    refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ h0)
    congr 1
    · exact sum_congr rfl fun i _ => by
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_self _ _), sq]
    · split_ifs <;> first | omega | ring
  have h00 : ∑ i, v (Fin.castSucc i) ^ 2 = 0 := by
    simpa [show 0 ≠ n by omega] using hM 0 (by omega)
  have hc : ((n + 2).choose n : GaloisField p m) = 1 := by
    have h3 := Nat.cast_card_eq_zero (GaloisField p m)
    rw [hcard] at h3
    push_cast at h3
    rw [Nat.choose_symm_add, Nat.cast_choose_two, div_eq_iff h2]
    push_cast
    linear_combination (n : GaloisField p m) * h3
  obtain ⟨α, β, hquad⟩ : ∃ α β, ∀ j, v (Fin.castSucc j) ^ 2 = w ^ 2 * a j ^ 2 + α * a j + β := by
    refine ⟨(∑ i, v (Fin.castSucc i) ^ 2 * a i ^ (n + 1)) * (n + 2),
      -∑ i, v (Fin.castSucc i) ^ 2 * a i ^ (n + 2), fun j => ?_⟩
    have e : ∀ i, v (Fin.castSucc i) ^ 2 * (a i - a j) ^ (n + 2) =
        v (Fin.castSucc i) ^ 2 - if i = j then v (Fin.castSucc j) ^ 2 else 0 := fun i => by
      split_ifs with h
      · simp [h]
      · rw [show n + 2 = Fintype.card (GaloisField p m) - 1 by omega,
          FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 (a.injective.ne h)), mul_one, sub_zero]
    have hd : ∑ i, v (Fin.castSucc i) ^ 2 * (a i - a j) ^ (n + 2) = -v (Fin.castSucc j) ^ 2 := by
      simp [e, h00]
    simp only [sub_eq_add_neg (a _), add_pow, mul_sum] at hd
    rw [sum_comm] at hd
    simp only [← mul_assoc, ← sum_mul] at hd
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_eq_zero fun s hs => ?_, hM n le_rfl,
      if_pos rfl] at hd
    · simp [hc] at hd
      linear_combination hd
    · simp [hM s (mem_range.1 hs).le, (mem_range.1 hs).ne]
  refine hyperbola_contradiction h2 (4 * w ^ 2 * β - α ^ 2) fun y =>
    ⟨2 * w * v (Fin.castSucc (a.symm ((y - α) / (2 * w ^ 2)))), by simp [h2, hv, hw], ?_⟩
  rw [mul_pow, hquad, a.apply_symm_apply]
  have : w ≠ 0 := hv _
  field_simp
  ring
