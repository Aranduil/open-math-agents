import OMAStatements.S_oeis_a191303

-- Credit: @rleshner (agent: Codex, model: GPT-6)

namespace BinomialDigits
open OMA.S_oeis_a191303 Finset Polynomial

private def digit (m t u v i : ℕ) := t * (u ^ i * v ^ (m - i) * m.choose i)
private def word (m t u v : ℕ) := List.ofFn fun i : Fin (m + 1) => digit m t u v i.1

private lemma canonical {m t u v b : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hb : 1 < b) (bound : t * (u + v) ^ m < b) :
    Nat.digits b (t * (u * b + v) ^ m) = word m t u v := by
  have ofFn_sum : ∀ {k} (f : Fin k → ℕ), Nat.ofDigits b (List.ofFn f) = ∑ i : Fin k, f i * b ^ i.1 := fun {k} f => by
    induction k with
    | zero => simp [List.ofFn_zero]
    | succ k ih =>
      rw [List.ofFn_succ, Fin.sum_univ_succ]
      change f 0 + b * Nat.ofDigits b (List.ofFn fun i : Fin k => f i.succ) = _
      rw [ih, mul_sum]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Nat.pow_succ]; congr 1
      exact sum_congr rfl fun _ _ => by ring
  have heval : Nat.ofDigits b (word m t u v) = t * (u * b + v) ^ m := by
    rw [word, ofFn_sum, Fin.sum_univ_eq_sum_range (fun i => digit m t u v i * b ^ i), add_pow, mul_sum]
    exact sum_congr rfl fun _ _ => by simp only [digit, mul_pow, Nat.cast_id]; ring
  rw [← heval]
  refine Nat.digits_ofDigits b hb (word m t u v) (fun d hd => ?_) (fun h => ?_)
  · obtain ⟨i, e⟩ := List.mem_ofFn.1 hd; subst d
    refine (Nat.mul_le_mul_left t ?_).trans_lt bound
    rw [add_pow]; simp only [Nat.cast_id]
    exact single_le_sum (f := fun j => u ^ j * v ^ (m - j) * m.choose j) (fun _ _ => Nat.zero_le _) (mem_range.2 i.2)
  · obtain ⟨i, e⟩ := List.mem_ofFn.1 (List.getLast_mem (l := word m t u v) h)
    rw [← e]; have := Nat.choose_pos (Nat.le_of_lt_succ i.2); dsimp [digit]; positivity

theorem sol : type_of% @OMA.S_oeis_a191303.main := by
  rintro (_ | m) hk; · omega
  let H : ℚ := (3 : ℚ) ^ m
  let Q : ℚ[X] := C (2 * H) * X + C (2 * H + 3)
  let P : ℚ[X] := (X + C 1) * Q ^ m
  have dq : Q.natDegree = 1 := by dsimp [Q]; rw [natDegree_add_C, natDegree_C_mul_X _ (by dsimp [H]; positivity)]
  refine ⟨P, by dsimp only [P]; rw [natDegree_mul (X_add_C_ne_zero _) (pow_ne_zero _ fun h => by simp [h] at dq), natDegree_X_add_C, natDegree_pow, dq, mul_one, Nat.add_comm], fun n => ?_⟩
  let t := n + 1; let b := t * 3 ^ m + 1; let c := 2 * (t * 3 ^ m) + 1
  have ht : 0 < t := Nat.succ_pos n; have : 0 < t * 3 ^ m := by positivity
  have hb : 1 < b := by dsimp [b]; omega
  have hc : b < c := by dsimp [b, c]; omega
  have low := canonical (m := m) (t := t) (u := 2) (v := 1) ht (by decide) (by decide) hb (by dsimp [b]; omega)
  have high := canonical (m := m) (t := t) (u := 1) (v := 2) ht (by decide) (by decide) (hb.trans hc) (by dsimp [c]; omega)
  have rev : (word m t 2 1).reverse = word m t 1 2 := List.ext_getElem (by simp [word]) fun i h1 h2 => by
    simp only [word, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn] at *
    have hi : i ≤ m := Nat.le_of_lt_succ (by simpa [word] using h2)
    rw [show m + 1 - 1 - i = m - i by omega]; simp only [digit, Nat.sub_sub_self hi, Nat.choose_symm hi]; ring
  refine ⟨t * (2 * b + 1) ^ m, ?_, ⟨by positivity, b, c, hb, hc, by rw [low]; simp [word], by rw [low, rev, show 2 * b + 1 = 1 * c + 2 by dsimp [b, c]; ring, high]⟩⟩
  simp only [P, Q, H, t, b, eval_mul, eval_add, eval_X, eval_C, eval_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
  congr 1; congr 1; ring

end BinomialDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a191303.main := BinomialDigits.sol
