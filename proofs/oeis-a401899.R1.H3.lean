import OMAReductions.R_oeis_a401899_R1

-- Step oeis-a401899.R1.H3: hypothesis H3 of reduction oeis-a401899.R1
-- Credit: @ardadogan05

namespace OMA.P_oeis_a401899_R1_H3

open OMA.S_oeis_a401899 Matrix

-- G 0 = [1], G (n+1) = S n, so that S (n+1) = S n ++ G n for every n
private def G : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => fibStr n

private lemma fibStr_succ (n : ℕ) : fibStr (n + 1) = fibStr n ++ G n := by
  rcases n <;> rfl

private lemma fibStr_length (n : ℕ) : (fibStr n).length = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction <;> simp [fibStr, Nat.fib_add_two, *] <;> ring

private lemma fibStr_prefix {m n : ℕ} (h : m ≤ n) : fibStr m <+: fibStr n :=
  Nat.rel_of_forall_rel_succ_of_le (· <+: ·) (fun k => ⟨_, (fibStr_succ k).symm⟩) h

private lemma map_fibWord {w : List ℕ} {m : ℕ} (h : w <+: fibStr m) :
    (List.range w.length).map fibWord = w := by
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  have hj' : j < (fibStr (j + 2)).length := by
    rw [fibStr_length]
    have := Nat.le_fib_add_one (j + 2 + 2)
    omega
  simp only [List.getElem_map, List.getElem_range, fibWord, List.getD_eq_getElem _ _ hj']
  rw [(fibStr_prefix (le_max_left (j + 2) m)).getElem hj',
    (h.trans (fibStr_prefix (le_max_right (j + 2) m))).getElem hj]

-- transfer matrix of a word
private noncomputable def T (r : ℝ) (l : List ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (l.map fun b =>
    let s : ℝ := if b = 0 then 1 else 1 / 2
    !![1 - s * r, s; -r, 1]).reverse.prod

private lemma T_append (r : ℝ) (a b : List ℕ) : T r (a ++ b) = T r b * T r a := by
  simp [T]

private lemma det_T (r : ℝ) (l : List ℕ) : (T r l).det = 1 := by
  unfold T
  induction l <;> simp_all [det_fin_two_of, ite_mul]

private lemma T_zero (l : List ℕ) :
    T 0 l = !![1, (l.map fun b => if b = 0 then (1 : ℝ) else 1 / 2).sum; 0, 1] := by
  unfold T
  induction l <;> simp_all [one_fin_two] <;> split_ifs <;> simp

private lemma cayley {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1) :
    A * A = A.trace • A - 1 := by
  rw [det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, trace_fin_two] <;> linarith

private lemma trace_adj (X : Matrix (Fin 2) (Fin 2) ℝ) : X.adjugate.trace = X.trace := by
  simp [adjugate_fin_two, trace_fin_two, add_comm]

private lemma key {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.det = 1) (hY : Y.det = 1)
    (h : X * (X * (Y * Y)) = 1) : Y.trace • Y = X.trace • X.adjugate := by
  have e := left_inv_eq_right_inv (show (X * X).adjugate * (X * X) = 1 by
    simp [adjugate_mul, hX]) (show X * X * (Y * Y) = 1 by rwa [mul_assoc])
  rw [adjugate_mul_distrib, cayley (show X.adjugate.det = 1 by simp [det_adjugate, hX]),
    cayley hY, trace_adj] at e
  exact (sub_left_inj.1 e).symm

-- traces of the Fibonacci transfer matrices
private noncomputable def f (r : ℝ) (n : ℕ) : ℝ := (T r (G n)).trace

private lemma f_rec (r : ℝ) (n : ℕ) : f r (n + 3) = f r (n + 2) * f r (n + 1) - f r n := by
  show (T r (fibStr (n + 1) ++ fibStr n)).trace =
    (T r (fibStr (n + 1))).trace * (T r (fibStr n)).trace - (T r (G n)).trace
  rw [fibStr_succ, T_append, T_append, trace_mul_comm, mul_assoc, cayley (det_T r _), mul_sub,
    mul_smul_comm, mul_one, trace_sub, trace_smul, smul_eq_mul, mul_comm]

-- the Fricke invariant, and no two of three consecutive traces vanish
private lemma fricke (r : ℝ) (n : ℕ) :
    f r n ^ 2 + f r (n + 1) ^ 2 + f r (n + 2) ^ 2 - f r n * f r (n + 1) * f r (n + 2) =
        4 + r ^ 2 / 4 ∧
      ¬(f r n * f r (n + 1) = 0 ∧ f r (n + 1) * f r (n + 2) = 0 ∧ f r n * f r (n + 2) = 0) := by
  induction n with
  | zero =>
    have h0 : f r 0 = 2 - r / 2 := by simp [f, T, G, trace_fin_two]; ring
    have h1 : f r 1 = 2 - r := by simp [f, T, G, fibStr, trace_fin_two]; ring
    have h2 : f r 2 = 2 - 3 * r + r ^ 2 / 2 := by
      simp [f, T, G, fibStr, trace_fin_two]; ring
    rw [h0, h1, h2]
    refine ⟨by ring, fun ⟨a, b, c⟩ => ?_⟩
    rcases mul_eq_zero.1 a with h | h
    · obtain rfl : r = 4 := by linarith
      norm_num at b
    · obtain rfl : r = 2 := by linarith
      norm_num at c
  | succ n ih =>
    rw [f_rec r n]
    exact ⟨by linear_combination ih.1, fun ⟨a, b, c⟩ =>
      ih.2 ⟨by linear_combination f r (n + 1) * a - c, a,
        by linear_combination f r (n + 2) * a - b⟩⟩

private lemma solution_aux : OMA.R_oeis_a401899_R1.H3 := by
  delta OMA.R_oeis_a401899_R1.H3
  intro D k hk r
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  have hD (w : List ℕ) (m : ℕ) (h : w <+: fibStr m) : D w.length r = T r w := by
    conv_rhs => rw [T, ← map_fibWord h, List.map_map]
    rfl
  have eU : fibStr (n + 2) = fibStr n ++ G n ++ fibStr n := by rw [fibStr, fibStr_succ]
  let V := G n ++ fibStr n ++ fibStr n
  let W := fibStr (n + 2) ++ fibStr (n + 2) ++ V ++ V
  have hW : W.length = 4 * Nat.fib (n + 4) := by
    have : (fibStr (n + 2)).length = Nat.fib (n + 4) := fibStr_length _
    simp only [W, V, eU, List.length_append] at this ⊢
    omega
  have e4 := hD W (n + 5) ⟨G n, by simp [W, V, fibStr, fibStr_succ, G]⟩
  have e1 := hD _ _ (List.prefix_refl (fibStr (n + 2)))
  rw [hW] at e4
  rw [fibStr_length] at e1
  have hr : T r W = 1 → r ≠ 0 := by
    rintro h rfl
    rw [T_zero] at h
    exact (List.sum_pos _ (List.forall_mem_map.2 fun b _ => by split_ifs <;> norm_num)
      (List.length_pos_iff.1 (by simp [hW]))).ne' (congr_fun₂ h 0 1)
  have h1 := (fricke r (n + 1)).1
  have h2 := (fricke r n).2
  have hu := det_T r (G n)
  have hv := det_T r (fibStr n)
  rw [e4, e1]
  simp only [f, G.eq_2, W, V, eU, fibStr_succ, T_append] at h1 h2 hr ⊢
  generalize T r (G n) = u at *
  generalize T r (fibStr n) = v at *
  have hA : (v * (u * v)).det = 1 := by simp [hu, hv]
  have hB : (v * (v * u)).det = 1 := by simp [hu, hv]
  have htr : (v * (v * u)).trace = (v * (u * v)).trace := by
    rw [← mul_assoc, trace_mul_comm, trace_mul_comm v, mul_assoc]
  generalize eA : v * (u * v) = A at *
  generalize eB : v * (v * u) = B at *
  refine ⟨fun h => ?_, fun ht => by simp [cayley hA, cayley hB, htr, ht]⟩
  by_contra ht
  have hAB : A = B.adjugate :=
    smul_right_injective _ ht ((key hB hA h).trans (by rw [htr]))
  have hBA : B * A = 1 := by rw [hAB, mul_adjugate, hB, one_smul]
  rw [← eA, ← eB, mul_assoc, mul_eq_one_comm] at hBA
  have e := key (show (v * u).det = 1 by simp [hu, hv]) hv
    (show v * u * (v * u * (v * v)) = 1 by simpa only [mul_assoc] using hBA)
  have hz := congrArg trace e
  have hyt := congrArg (fun X => trace (X * (v * u))) e
  rw [← eB] at htr
  simp [trace_adj, trace_mul_comm v u] at hz
  simp [adjugate_mul, htr, hu, hv, trace_mul_comm v u] at hyt
  generalize v.trace = y at *
  generalize (u * v).trace = z at *
  generalize A.trace = t at *
  have hy : y = 0 := by
    have : (y * r) ^ 2 = 0 := by
      linear_combination (-4 * y ^ 2) * h1 + 4 * (y ^ 2 - 4) * hz +
        4 * (y * t + 2 * z - y ^ 2 * z) * hyt
    simpa [hr h] using this
  have hz0 : z = 0 := by simpa [hy] using hz.symm
  exact h2 (by simp [hy, hz0])

end OMA.P_oeis_a401899_R1_H3

theorem OMA.solution : OMA.R_oeis_a401899_R1.H3 :=
  OMA.P_oeis_a401899_R1_H3.solution_aux
