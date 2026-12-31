import OMAReductions.R_primitive_words_not_cf_R2
import Mathlib

-- Based on the proof by @GusEllerm.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400819
namespace OMA.PrimitiveUUV

theorem per_of_rep (x : List Bool) (k p : ℕ) (hk : 1 ≤ k) (hx : x.length = p) (w : List Bool)
    (hw : w = (List.replicate k x).flatten) :
    ∀ j, j + p < w.length → w[j + p]? = w[j]? := by
  obtain _ | k := k
  · omega
  have l : w = x ++ (List.replicate k x).flatten := by
    rw [hw, List.replicate_succ, List.flatten_cons]
  have r : w = (List.replicate k x).flatten ++ x := by
    rw [hw, List.replicate_succ', List.flatten_append]
    simp
  intro j hj
  rw [l, List.length_append] at hj
  trans (List.replicate k x).flatten[j]?
  · rw [l, List.getElem?_append_right, hx, Nat.add_sub_cancel] <;> omega
  · rw [r, List.getElem?_append_left] <;> omega

theorem per_iter (w : List Bool) (p : ℕ) (hp : ∀ j, j + p < w.length → w[j + p]? = w[j]?) :
    ∀ q j, j + p * q < w.length → w[j + p * q]? = w[j]? := by
  intro q
  induction q with
  | zero => intro j _; simp
  | succ q ih =>
    intro j hj
    rw [Nat.mul_succ, ← Nat.add_assoc] at hj ⊢
    rw [hp _ hj, ih j (by omega)]

end OMA.PrimitiveUUV

open OMA.PrimitiveUUV in
theorem OMA.solution : OMA.R_primitive_words_not_cf_R2.H3 := by
  intro u v huv hne
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_nil] at hl
    apply hne
    rw [List.eq_nil_of_length_eq_zero (show u.length = 0 by omega),
      List.eq_nil_of_length_eq_zero (show v.length = 0 by omega)]
  · rintro ⟨x, k, hk, hw⟩
    apply hne
    generalize hW : u ++ u ++ v = w at hw
    obtain ⟨n, hn⟩ : ∃ n, u.length = n := ⟨_, rfl⟩
    obtain ⟨p, hpx⟩ : ∃ p, x.length = p := ⟨_, rfl⟩
    have hwlen : w.length = 3 * n := by
      rw [← hW]
      simp only [List.length_append]
      omega
    have hkx : w.length = k * p := by
      rw [hw, ← hpx]
      simp [List.length_flatten, List.sum_replicate]
    have hper := per_of_rep x k p (by omega) hpx w hw
    have hit := per_iter w p hper
    have hdouble : (u ++ u).length = 2 * n := by rw [List.length_append, hn, two_mul]
    have hu1 : ∀ i, i < n → w[i]? = u[i]? := by
      intro i hi
      rw [← hW, List.getElem?_append_left, List.getElem?_append_left] <;> omega
    have hu2 : ∀ i, i < n → w[i + n]? = u[i]? := by
      intro i hi
      rw [← hW, List.getElem?_append_left, List.getElem?_append_right, hn, Nat.add_sub_cancel] <;> omega
    have hv : ∀ i, i < n → w[i + 2 * n]? = v[i]? := by
      intro i hi
      rw [← hW, List.getElem?_append_right, hdouble, Nat.add_sub_cancel] <;> omega
    have huu : ∀ i, i < n → w[i + n]? = w[i]? :=
      fun i hi => (hu2 i hi).trans (hu1 i hi).symm
    have key : ∀ i, i < n → w[i + n]? = w[i + 2 * n]? := by
      intro i hi
      have hp : 0 < p := by
        rcases Nat.eq_zero_or_pos p with h0 | h0
        · subst h0
          rw [Nat.mul_zero] at hkx
          omega
        · exact h0
      by_cases hk3 : 3 ≤ k
      · have hpn : p ≤ n := by
          have := Nat.mul_le_mul_right p hk3
          omega
        obtain ⟨r, q, hdiv, hr⟩ : ∃ r q, r + p * q = i + n ∧ r < p :=
          ⟨_, _, Nat.mod_add_div (i + n) p, Nat.mod_lt _ hp⟩
        rw [← hdiv, hit q r (by omega),
          show i + 2 * n = r + n + p * q by omega,
          hit q (r + n) (by omega), huu r (by omega)]
      · have hk2 : k = 2 := by omega
        subst hk2
        rw [show i + 2 * n = p - n + i + p by omega, hper _ (by omega)]
        by_cases hih : i < p - n
        · rw [huu i hi, ← huu (p - n + i) (by omega),
            show p - n + i + n = i + p by omega, hper i (by omega)]
        · rw [show i + n = i - (p - n) + p by omega, hper _ (by omega),
            ← huu (i - (p - n)) (by omega),
            show i - (p - n) + n = p - n + i by omega]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [← hu2 i hi, ← hv i hi, key i hi]
    · rw [List.getElem?_eq_none_iff.mpr (by omega), List.getElem?_eq_none_iff.mpr (by omega)]
